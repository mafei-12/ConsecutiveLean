import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp

/-! Asymptotic scales exp(-n x) with polynomial coefficients in x.
The definition uses genuine limits on the real axis. -/
noncomputable section
open Filter Polynomial Real Finset
open scoped Topology
namespace LogScale
abbrev Row := ℕ → ℝ[X]
abbrev Fn := ℝ → ℝ

def remainder (f : Fn) (P : Row) : ℕ → Fn
  | 0 => fun x => f x - (P 0).eval x
  | n+1 => fun x => exp x * remainder f P n x - (P (n+1)).eval x

def Expansion (f : Fn) (P : Row) : Prop :=
  ∀ n, Tendsto (remainder f P n) atTop (𝓝 0)

variable {f g : Fn} {P Q : Row}

lemma Expansion.add (h : Expansion f P) (k : Expansion g Q) :
    Expansion (fun x => f x + g x) (fun n => P n + Q n) := by
  intro n
  have e : remainder (fun x => f x + g x) (fun n => P n + Q n) n =
      fun x => remainder f P n x + remainder g Q n x := by
    induction n with
    | zero => funext; simp [remainder]; ring
    | succ n ih => funext; simp only [remainder,ih,eval_add]; ring
  rw [e]
  simpa using (h n).add (k n)

lemma Expansion.const_mul (h : Expansion f P) (c : ℝ) :
    Expansion (fun x => c * f x) (fun n => C c * P n) := by
  intro n
  have e : remainder (fun x => c * f x) (fun n => C c * P n) n =
      fun x => c * remainder f P n x := by
    induction n with
    | zero => funext; simp [remainder]; ring
    | succ n ih => funext; simp only [remainder,ih,eval_mul,eval_C]; ring
  rw [e]
  simpa using (h n).const_mul c

lemma expand_zero : Expansion (fun _ => 0) (fun _ => 0) := by
  intro n
  have h : remainder (fun _ => 0) (fun _ => 0) n = fun _ => 0 := by
    induction n with
    | zero => simp [remainder]
    | succ n ih => simp [remainder,ih]
  rw [h]
  exact tendsto_const_nhds

lemma expand_sum {ι : Type} (S : Finset ι) (F : ι → Fn) (A : ι → Row)
    (h : ∀ i, Expansion (F i) (A i)) :
    Expansion (fun x => ∑ i ∈ S, F i x) (fun n => ∑ i ∈ S, A i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using expand_zero
  | @insert a S ha ih => simp only [sum_insert ha]; exact (h a).add ih

def shift (P : Row) (j n : ℕ) : ℝ[X] := if j ≤ n then P (n-j) else 0

lemma Expansion.down (h : Expansion f P) :
    Expansion (fun x => f x / exp x) (shift P 1) := by
  have b : remainder (fun x => f x / exp x) (shift P 1) 0 = fun x => f x / exp x := by
    simp [remainder,shift]
  intro n
  cases n with
  | zero =>
    rw [b]
    have z := ((h 0).div_atTop Real.tendsto_exp_atTop).add (P 0).tendsto_div_exp_atTop
    simp only [zero_add] at z
    apply z.congr
    intro x
    simp only [remainder]; ring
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

lemma Expansion.divide (h : Expansion f P) (j : ℕ) :
    Expansion (fun x => f x / exp x ^ j) (shift P j) := by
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

lemma poly_zero (p : ℝ[X]) (hp : Tendsto (fun x : ℝ => p.eval x) atTop (𝓝 0)) : p = 0 := by
  have le : p.degree ≤ 0 := le_of_not_gt fun h =>
    not_tendsto_atTop_of_tendsto_nhds hp.abs ((p.abs_tendsto_atTop_iff).mpr h)
  have e := eq_C_of_degree_le_zero le
  rw [e] at hp ⊢
  simp only [eval_C] at hp
  rw [tendsto_nhds_unique tendsto_const_nhds hp, map_zero]

lemma Expansion.vanish (h : Expansion f P) (hz : ∀ᶠ x in atTop, f x = 0) (n : ℕ) : P n = 0 := by
  have hr (m : ℕ) : P m = 0 ∧ ∀ᶠ x in atTop, remainder f P m x = 0 := by
    induction m with
    | zero =>
      have a := h 0
      have e : P 0 = 0 := by
        apply poly_zero
        have b := a.neg
        rw [neg_zero] at b
        apply b.congr'
        filter_upwards [hz] with x hx
        simp [remainder,hx]
      exact ⟨e,by simpa [remainder,e] using hz⟩
    | succ m ih =>
      have e : P (m+1) = 0 := by
        apply poly_zero
        have b := (h (m+1)).neg
        rw [neg_zero] at b
        apply b.congr'
        filter_upwards [ih.2] with x hx
        simp [remainder,hx]
      refine ⟨e,?_⟩
      filter_upwards [ih.2] with x hx
      simp [remainder,hx,e]
  exact (hr n).1
end LogScale
