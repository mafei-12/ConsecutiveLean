import WeakRows

/-! No exponential-polynomial differential equation, assuming only an
undifferentiated expansion with successive record log degrees. -/
noncomputable section
open Filter Polynomial Real Finset
namespace LogScale

def twisted (M : ℕ) (q : ℝ[X]) (P : Row) : Row := fun n =>
  ∑ j ∈ range (M+1), C (q.coeff j) * shift P (M-j) n

lemma WeakRows.poly {f : Fn} {P : Row} (h : WeakRows f P) (q : ℝ[X]) (M : ℕ)
    (hq : q.natDegree ≤ M) :
    WeakRows (fun x => q.eval (exp x) * f x / exp x ^ M) (twisted M q P) := by
  have he := sumRows (range (M+1)) (fun j x => q.coeff j * (f x / exp x ^ (M-j)))
    (fun j n => C (q.coeff j) * shift P (M-j) n)
    (fun j => (h.divide (M-j)).const_mul (q.coeff j))
  convert! he using 1
  funext x
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq),sum_mul,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [pow_sub₀ _ (exp_ne_zero x) hle]
  field_simp

def Staircase (P : Row) : Prop :=
  (∀ n k, n < 2*k → (P n).coeff k = 0) ∧ ∀ k, (P (2*k)).coeff k ≠ 0

lemma Staircase.coeff {P : Row} (h : Staircase P) (M : ℕ) (q : ℝ[X]) (i k : ℕ) :
    (twisted M q (jet P i) (2*k)).coeff k =
      q.coeff M * ((-(↑(2*k):ℝ))^i * (P (2*k)).coeff k) := by
  unfold twisted
  rw [finsetSum_coeff, sum_eq_single_of_mem M (mem_range.mpr (by omega)) (by
    intro j hj e
    rw [mem_range] at hj
    rw [coeff_C_mul,shift]
    split
    · rw [jet_coeff _ _ _ _ (fun l hl => h.1 _ l (by omega)),
        h.1 _ k (by omega),mul_zero,mul_zero]
    · simp)]
  rw [coeff_C_mul, shift, Nat.sub_self,if_pos (by omega),Nat.sub_zero,
      jet_coeff _ _ _ _ (fun l hl => h.1 _ l (by omega))]

def Independent (v : ℕ → Fn) : Prop :=
  ∀ (d : ℕ) (q : ℕ → ℝ[X]), (∀ x, ∑ i ∈ range (d+1), (q i).eval (exp x) * v i x = 0) →
    ∀ i ≤ d, q i = 0

lemma roots {d : ℕ} (a : ℕ → ℝ)
    (h : ∀ k : ℕ, ∑ i ∈ range (d+1), a i * (-(↑(2*k) : ℝ))^i = 0) :
    ∀ i ≤ d, a i = 0 := by
  let p : ℝ[X] := ∑ i ∈ range (d+1), C (a i) * X^i
  have hp : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun k : ℕ => -((↑(2*k) : ℝ))) := by
      intro i j e
      have eq : 2*i = 2*j := by exact_mod_cast neg_injective e
      omega
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨k,rfl⟩
    simp only [p,Set.mem_ofPred_eq,eval_zero,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
    exact h k
  intro i hi
  have e : p.coeff i = a i := by
    simp [p,finsetSum_coeff,coeff_C_mul,coeff_X_pow,show i < d+1 by omega]
  rw [← e,hp,coeff_zero]

theorem independent {f : Fn} {P : Row}
    (hf : Expansion f P) (df : ∀ i, Differentiable ℝ (iteratedDeriv i f))
    (hp : Staircase P) : Independent (fun i => iteratedDeriv i f) := by
  intro d q eq i ile
  by_contra bad
  let s := (range (d+1)).filter (fun j => q j ≠ 0)
  have hne : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩⟩
  obtain ⟨a,ha,hm⟩ := s.exists_max_image (fun j => (q j).natDegree) hne
  let M := (q a).natDegree
  have le (j : ℕ) (hj : j ∈ range (d+1)) : (q j).natDegree ≤ M := by
    by_cases e : q j = 0
    · simp [e]
    exact hm j (mem_filter.mpr ⟨hj,e⟩)
  let b := fun j => (q j).coeff M
  have zeros (k : ℕ) : ∑ j ∈ range (d+1), b j * (-(↑(2*k) : ℝ))^j = 0 := by
    have ex : WeakRows (fun x => ∑ j ∈ range (d+1),
        (q j).eval (exp x) * iteratedDeriv j f x / exp x ^ M)
        (fun n => ∑ j ∈ range (d+1), twisted M (q j) (jet P j) n) := by
      suffices aux : ∀ t : Finset ℕ, t ⊆ range (d+1) →
          WeakRows (fun x => ∑ j ∈ t, (q j).eval (exp x) * iteratedDeriv j f x / exp x ^ M)
            (fun n => ∑ j ∈ t, twisted M (q j) (jet P j) n) from aux _ (Subset.refl _)
      intro t
      induction t using Finset.induction_on with
      | empty => intro; simpa using zeroRows
      | @insert j t hj ih =>
        intro ht
        simp only [sum_insert hj]
        exact ((hf.weak.all_jets df j).poly _ M (le j (ht (mem_insert_self j t)))).add
          (ih (Subset.trans (subset_insert _ _) ht))
    have e := ex.vanish (fun x => by simp only [div_eq_mul_inv, ← sum_mul,eq,zero_mul]) (2*k)
    have ec := congrArg (fun z : ℝ[X] => z.coeff k) e
    simp only [finsetSum_coeff, hp.coeff, coeff_zero] at ec
    apply (mul_eq_zero.mp (show (∑ j ∈ range (d+1), b j * (-(↑(2*k) : ℝ))^j) *
        (P (2*k)).coeff k = 0 from by
      rw [sum_mul]; simpa only [b,mul_assoc] using ec)).resolve_right (hp.2 k)
  have hb := roots b zeros a (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1))
  exact (mem_filter.mp ha).2 (leadingCoeff_eq_zero.mp hb)

end LogScale
