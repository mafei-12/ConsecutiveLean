import Independence

/-! A triangular change of differential operators with coefficients in R[exp x]. -/
noncomputable section
open Polynomial Real Finset
namespace LogScale

def Low (v : ℕ → Fn) (n : ℕ) (f : Fn) : Prop :=
  ∃ q : ℕ → ℝ[X], ∀ x, f x = ∑ i ∈ range n, (q i).eval (exp x) * v i x

variable {v : ℕ → Fn} {m n : ℕ} {f g : Fn}

lemma low_zero : Low v n (fun _ => 0) := ⟨fun _ => 0, by simp⟩

lemma low_basis (h : m < n) : Low v n (v m) := by
  refine ⟨fun i => if i = m then 1 else 0, ?_⟩
  intro x
  rw [sum_eq_single_of_mem m (mem_range.mpr h) (by
    intro j _ hj
    simp [hj])]
  simp

lemma Low.add (a : Low v n f) (b : Low v n g) : Low v n (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨fun i => p i + q i,by simp only [hp,hq,eval_add,add_mul,sum_add_distrib,forall_const]⟩

lemma Low.scale (h : Low v n f) (p : ℝ[X]) :
    Low v n (fun x => p.eval (exp x) * f x) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨fun i => p*q i,by simp only [hq,eval_mul,mul_sum,mul_assoc,forall_const]⟩

lemma low_sum (s : Finset ℕ) (F : ℕ → Fn) (h : ∀ i ∈ s, Low v n (F i)) :
    Low v n (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (low_zero (v := v) (n := n))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Low.mono (h : Low v n f) (le : n ≤ m) : Low v m f := by
  obtain ⟨q,rfl'⟩ := h
  rw [funext rfl']
  exact low_sum _ (fun i x => (q i).eval (exp x) * v i x)
    (fun i hi => (low_basis ((mem_range.mp hi).trans_le le)).scale (q i))

def ChainDeriv (v : ℕ → Fn) := ∀ i x, HasDerivAt (v i) (v (i+1) x) x

lemma Low.diff (h : Low v n f) (dv : ChainDeriv v) :
    Differentiable ℝ f ∧ Low v (n+1) (deriv f) := by
  obtain ⟨q,hq⟩ := h
  let F : ℕ → Fn := fun i x => (q i).eval (exp x) * v i x
  let G : ℕ → Fn := fun i x =>
    ((q i).derivative * X).eval (exp x) * v i x + (q i).eval (exp x) * v (i+1) x
  have hd (x : ℝ) : HasDerivAt f (∑ i ∈ range n, G i x) x := by
    rw [show f = fun x => ∑ i ∈ range n, F i x from funext hq]
    apply HasDerivAt.fun_sum (A := F) (A' := fun i => G i x)
    intro i _
    simpa only [F,G,eval_mul,eval_X,Function.comp_def] using!
      ((((q i).hasDerivAt (exp x)).comp x (hasDerivAt_exp x)).mul (dv i x))
  refine ⟨fun x => (hd x).differentiableAt,?_⟩
  rw [show deriv f = _ from funext fun x => (hd x).deriv]
  apply low_sum
  intro i hi
  rw [mem_range] at hi
  exact ((low_basis (v := v) (show i < n+1 by omega)).scale ((q i).derivative * X)).add
    ((low_basis (show i+1 < n+1 by omega)).scale (q i))

lemma Independent.top (h : Independent v) (hf : Low v n f) (p : ℝ[X])
    (he : ∀ x, f x + p.eval (exp x) * v n x = 0) : p = 0 := by
  obtain ⟨q,hq⟩ := hf
  let a := fun i => if i = n then p else q i
  suffices eq : ∀ x, ∑ i ∈ range (n+1), (a i).eval (exp x) * v i x = 0 by
    simpa [a] using h n a eq n le_rfl
  intro x
  rw [sum_range_succ,show a n = p by simp [a],← he x,hq]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [a,(mem_range.mp hi).ne]

/-- A first-order recurrence with unit derivative coefficient changes each
order by a linear combination of strictly lower orders. -/
theorem triangular {w : ℕ → Fn} (dv : ChainDeriv v) (h0 : w 0 = v 0)
    (p : ℕ → ℝ[X]) (hrec : ∀ n x, w (n+1) x = deriv (w n) x + (p n).eval (exp x) * w n x)
    (n : ℕ) : ∃ g, Low v n g ∧ ∀ x, w n x = v n x + g x := by
  induction n with
  | zero => exact ⟨_,low_zero,by simp [h0]⟩
  | succ n ih =>
    obtain ⟨g,hg,e⟩ := ih
    obtain ⟨dg,hg'⟩ := hg.diff dv
    have hw : Low v (n+1) (w n) := by
      rw [funext e]
      exact (low_basis (Nat.lt_succ_self n)).add (hg.mono (by omega))
    refine ⟨_,hg'.add (hw.scale (p n)),?_⟩
    intro x
    have hd : deriv (w n) x = v (n+1) x + deriv g x := by
      rw [funext e]
      exact ((dv n x).add (dg x).hasDerivAt).deriv
    rw [hrec,hd,add_assoc]

theorem Independent.transform (h : Independent v) {w : ℕ → Fn} (dv : ChainDeriv v)
    (h0 : w 0 = v 0) (p : ℕ → ℝ[X])
    (hrec : ∀ n x, w (n+1) x = deriv (w n) x + (p n).eval (exp x) * w n x) :
    Independent w := by
  intro d q eq
  induction d with
  | zero =>
    intro i hi
    have := Nat.eq_zero_of_le_zero hi
    subst i
    apply h.top (n := 0) low_zero
    intro x
    simpa [h0] using eq x
  | succ d ih =>
    obtain ⟨g,hg,e⟩ := triangular dv h0 p hrec (d+1)
    have low : Low v (d+1) (fun x => ∑ i ∈ range (d+1), (q i).eval (exp x) * w i x) := by
      apply low_sum _ (fun i x => (q i).eval (exp x) * w i x)
      intro i hi
      obtain ⟨b,hb,eb⟩ := triangular dv h0 p hrec i
      rw [mem_range] at hi
      have hw : Low v (d+1) (w i) := by
        rw [funext eb]
        exact (low_basis hi).add (hb.mono hi.le)
      exact hw.scale _
    have last : q (d+1) = 0 := by
      apply h.top (low.add (hg.scale (q (d+1))))
      intro x
      have hx := eq x
      rw [sum_range_succ,e,mul_add] at hx
      rw [add_assoc, add_comm ((q (d+1)).eval (exp x) * g x)]
      exact hx
    intro i hi
    rcases hi.eq_or_lt with a|a
    · rwa [a]
    · apply ih _ _ (by omega)
      intro x
      simpa only [sum_range_succ _ (d+1),last,eval_zero,zero_mul,add_zero] using eq x
end LogScale
