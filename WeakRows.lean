import Weak

/-! Weak expansions use the very same remainders as Expansion.
The derivative rule below makes no estimate on the derivative of a little-o. -/
noncomputable section
open Filter Polynomial Real Finset
open scoped Topology
namespace LogScale

def WeakRows (f : Fn) (P : Row) : Prop := ∀ n, Weak (remainder f P n)
variable {f g : Fn} {P Q : Row}

lemma Expansion.weak (h : Expansion f P) : WeakRows f P :=
  fun n => weak_of_limit (h n)

lemma WeakRows.add (h : WeakRows f P) (k : WeakRows g Q) :
    WeakRows (fun x => f x + g x) (fun n => P n + Q n) := by
  intro n
  have e : remainder (fun x => f x + g x) (fun n => P n + Q n) n =
      fun x => remainder f P n x + remainder g Q n x := by
    induction n with
    | zero => funext; simp [remainder]; ring
    | succ n ih => funext; simp only [remainder,ih,eval_add]; ring
  rw [e]
  exact (h n).add (k n)

lemma WeakRows.const_mul (h : WeakRows f P) (c : ℝ) :
    WeakRows (fun x => c * f x) (fun n => C c * P n) := by
  intro n
  have e : remainder (fun x => c * f x) (fun n => C c * P n) n =
      fun x => c * remainder f P n x := by
    induction n with
    | zero => funext; simp [remainder]; ring
    | succ n ih => funext; simp only [remainder,ih,eval_mul,eval_C]; ring
  rw [e]
  exact (h n).scale c

lemma zeroRows : WeakRows (fun _ => 0) (fun _ => 0) := expand_zero.weak

lemma sumRows {ι : Type} (S : Finset ι) (F : ι → Fn) (A : ι → Row)
    (h : ∀ i, WeakRows (F i) (A i)) :
    WeakRows (fun x => ∑ i ∈ S, F i x) (fun n => ∑ i ∈ S, A i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zeroRows
  | @insert a S ha ih => simp only [sum_insert ha]; exact (h a).add ih

lemma WeakRows.down (h : WeakRows f P) :
    WeakRows (fun x => f x / exp x) (shift P 1) := by
  have b : remainder (fun x => f x / exp x) (shift P 1) 0 = fun x => f x / exp x := by
    simp [remainder,shift]
  intro n
  cases n with
  | zero =>
    rw [b]
    have z := (h 0).down.add (weak_of_limit (P 0).tendsto_div_exp_atTop)
    convert! z using 1
    funext x; simp only [remainder]; ring
  | succ n =>
    have e : remainder (fun x => f x / exp x) (shift P 1) (n+1) = remainder f P n := by
      induction n with
      | zero =>
        funext x
        simp [shift,remainder]
        field_simp
      | succ n ih =>
        funext x
        rw [remainder,ih]
        simp [remainder,shift]
    rw [e]
    exact h n

lemma WeakRows.divide (h : WeakRows f P) (j : ℕ) :
    WeakRows (fun x => f x / exp x ^ j) (shift P j) := by
  induction j with
  | zero => simpa [shift,show shift P 0 = P by funext n; simp [shift]] using h
  | succ j ih =>
    have eq : shift (shift P j) 1 = shift P (j+1) := by
      funext n
      unfold shift
      split_ifs <;> first | rfl | omega | congr 1; omega
    have he : (fun x => f x / exp x ^ (j+1)) = fun x => f x / exp x ^ j / exp x := by
      funext x; rw [pow_succ]; ring
    rw [he,← eq]
    exact ih.down


lemma WeakRows.vanish (h : WeakRows f P) (hz : ∀ x, f x = 0) (n : ℕ) : P n = 0 := by
  have hr (m : ℕ) : P m = 0 ∧ ∀ x, remainder f P m x = 0 := by
    induction m with
    | zero =>
      have a : Weak (fun x : ℝ => (P 0).eval x) := by
        simpa only [remainder,hz,zero_sub,neg_neg] using (h 0).neg
      have e := a.poly_zero
      exact ⟨e,by simp [remainder,e,hz]⟩
    | succ m ih =>
      have a : Weak (fun x : ℝ => (P (m+1)).eval x) := by
        simpa only [remainder,ih.2,mul_zero,zero_sub,neg_neg] using (h (m+1)).neg
      have e := a.poly_zero
      exact ⟨e,by simp [remainder,e,ih.2]⟩
  exact (hr n).1

lemma rem_diff (df : Differentiable ℝ f) (P : Row) (n : ℕ) :
    Differentiable ℝ (remainder f P n) := by
  induction n with
  | zero => exact df.sub (fun x => ((P 0).hasDerivAt x).differentiableAt)
  | succ n ih =>
    exact (Real.differentiable_exp.mul ih).sub (fun x => ((P (n+1)).hasDerivAt x).differentiableAt)

def nextRow (P : Row) : Row := fun n => derivative (P n) - C (n:ℝ) * P n

lemma rem_deriv (df : Differentiable ℝ f) (P : Row) (n : ℕ) (x : ℝ) :
    remainder (deriv f) (nextRow P) n x =
    deriv (remainder f P n) x - n * remainder f P n x := by
  induction n with
  | zero =>
    have e := ((df x).hasDerivAt.sub ((P 0).hasDerivAt x)).deriv
    rw [show deriv (remainder f P 0) x = _ from e]
    simp [remainder,nextRow]
  | succ n ih =>
    have e := (((hasDerivAt_exp x).mul ((rem_diff df P n x).hasDerivAt)).sub
      ((P (n+1)).hasDerivAt x)).deriv
    rw [show deriv (remainder f P (n+1)) x = _ from e]
    simp only [remainder,ih,nextRow,eval_sub,eval_mul,eval_C,Nat.cast_add,Nat.cast_one]
    ring

lemma WeakRows.diff (h : WeakRows f P) (df : Differentiable ℝ f) :
    WeakRows (deriv f) (nextRow P) := by
  intro n
  have e := ((h n).diff (rem_diff df P n)).add ((h n).scale (-(n:ℝ)))
  convert! e using 1
  funext x
  rw [rem_deriv df]; ring

lemma WeakRows.all_jets (h : WeakRows f P) (df : ∀ i, Differentiable ℝ (iteratedDeriv i f))
    (i : ℕ) : WeakRows (iteratedDeriv i f) (jet P i) := by
  induction i with
  | zero => simpa [jet] using h
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact ih.diff (df i)

end LogScale
