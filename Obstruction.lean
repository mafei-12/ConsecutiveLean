import Tower

/-! Obstruction to polynomial-coefficient Euler equations.
Write r = exp (2 x). An Ore operator in r and r d/dr becomes, after
dividing by the largest exponential, a sum exp(-j x) B_j(d/dx).
The analytic input is explicitly required, not postulated. -/

noncomputable section
open Filter Polynomial Real Finset
namespace LogScale

def jet (P : Row) : ℕ → Row
  | 0 => P
  | i+1 => fun n => derivative (jet P i n) - C (n:ℝ) * jet P i n

def action (p : ℝ[X]) (f : Fn) (x : ℝ) : ℝ :=
  ∑ i ∈ range (p.natDegree + 1), p.coeff i * iteratedDeriv i f x

def actRow (p : ℝ[X]) (P : Row) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (p.natDegree + 1), C (p.coeff i) * jet P i n

def Equation (f : Fn) (B : ℕ → ℝ[X]) (d : ℕ) : Prop :=
  ∀ᶠ x in atTop, (∑ j ∈ range (d+1), action (B j) f x / exp x ^ j) = 0

def SmoothExpansion (f : Fn) (P : Row) : Prop :=
  ∀ i, Expansion (iteratedDeriv i f) (jet P i)

lemma SmoothExpansion.action_exp {f : Fn} {P : Row} (hf : SmoothExpansion f P) (p : ℝ[X]) :
    Expansion (action p f) (actRow p P) :=
  expand_sum _ (fun i x => p.coeff i * iteratedDeriv i f x)
    (fun i n => C (p.coeff i) * jet P i n) (fun i => (hf i).const_mul _)

lemma SmoothExpansion.recursion {f : Fn} {P : Row} (hf : SmoothExpansion f P)
    {B : ℕ → ℝ[X]} {d} (he : Equation f B d) (n : ℕ) :
    (∑ j ∈ range (d+1), shift (actRow (B j) P) j n) = 0 :=
  (expand_sum (range (d+1)) (fun j x => action (B j) f x / exp x ^ j)
    (fun j => shift (actRow (B j) P) j)
    (fun j => (hf.action_exp (B j)).divide j)).vanish he n

lemma jet_coeff (P : Row) (n k i : ℕ) (h : ∀ m > k, (P n).coeff m = 0) :
    (jet P i n).coeff k = (-(n:ℝ))^i * (P n).coeff k := by
  induction i generalizing k with
  | zero => simp [jet]
  | succ i ih =>
    simp only [jet,coeff_sub,coeff_derivative,coeff_C_mul,ih k h,
      ih (k+1) (fun m hm => h m (by omega)), h (k+1) (by omega),pow_succ]
    ring

lemma top_action (p : ℝ[X]) (P : Row) (n k : ℕ) (h : ∀ m > k, (P n).coeff m = 0) :
    (actRow p P n).coeff k = p.eval (-(n:ℝ)) * (P n).coeff k := by
  simp only [actRow,finsetSum_coeff,coeff_C_mul,jet_coeff P n k _ h]
  rw [eval_eq_sum_range,sum_mul]
  simp only [mul_assoc]

/-- New logarithmic degree at scale n forces -n to be an indicial root. -/
theorem indicial_root {f : Fn} {P : Row} (hf : SmoothExpansion f P)
    {B : ℕ → ℝ[X]} {d} (he : Equation f B d) (n k : ℕ)
    (h : ∀ m ≤ n, ∀ l > k, (P m).coeff l = 0)
    (hprev : ∀ m < n, (P m).coeff k = 0) (hc : (P n).coeff k ≠ 0) :
    (B 0).eval (-(n:ℝ)) = 0 := by
  have e := congrArg (fun p : ℝ[X] => p.coeff k) (hf.recursion he n)
  simp only [finsetSum_coeff,coeff_zero] at e
  rw [sum_eq_single_of_mem 0 (by simp) (by
    intro j hj hne
    unfold shift
    split
    · rw [top_action _ _ _ _ (h _ (by omega)),hprev _ (by omega),mul_zero]
    · exact coeff_zero _)] at e
  simp only [shift,zero_le,if_true,Nat.sub_zero,top_action _ _ _ _ (h n le_rfl)] at e
  exact (mul_eq_zero.mp e).resolve_right hc

/-- With infinitely many record degrees no nontrivial equation is possible. -/
theorem obstruction {f : Fn} {P : Row} (hf : SmoothExpansion f P)
    (bound : ∀ n k, n < 2*k → (P n).coeff k = 0)
    (diag : ∀ k, (P (2*k)).coeff k ≠ 0) (B : ℕ → ℝ[X]) (d : ℕ) (hB : B 0 ≠ 0) :
    ¬ Equation f B d := by
  intro he
  apply hB
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun k : ℕ => -((↑(2*k) : ℝ))) := by
    intro i j e
    have eq : 2*i = 2*j := by exact_mod_cast neg_injective e
    omega
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨k,rfl⟩
  simp only [Set.mem_ofPred_eq,eval_zero]
  exact indicial_root hf he (2*k) k (fun m hm l hl => bound m l (by omega))
    (fun m hm => bound m k hm) (diag k)

end LogScale
