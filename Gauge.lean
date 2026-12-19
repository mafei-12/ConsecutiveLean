import Triangular
import Bridge
import Mathlib.Analysis.Complex.RealDeriv

/-! Pullback along z = -exp(2 x), and removal of the exponential factor.
The elementary terms removed in the manuscript are beyond every order. -/
noncomputable section
open Polynomial Real Filter Finset
open scoped Topology ContDiff
namespace LogScale

def point (x : ℝ) := -(exp x)^2
def speed (x : ℝ) := -2 * exp x ^ 2
def factor (x : ℝ) := exp x ^ 4 * exp (-(exp x ^ 6)/6)
def scaled (v : ℕ → Fn) (n : ℕ) (x : ℝ) :=
  speed x ^ n * factor x * v n (point x)
def correction (n : ℕ) : ℝ[X] := (X : ℝ[X])^6 - C (4 + 2*(n:ℝ))

lemma point_d (x : ℝ) : HasDerivAt point (speed x) x := by
  convert! ((hasDerivAt_exp x).fun_pow 2).neg using 1
  simp [speed]; ring

lemma speed_d (x : ℝ) : HasDerivAt speed (2 * speed x) x := by
  convert! ((hasDerivAt_exp x).fun_pow 2).const_mul (-2) using 1
  simp [speed]; ring

lemma speed_pow (x : ℝ) (n : ℕ) :
    HasDerivAt (fun y => speed y ^ n) (2 * n * speed x ^ n) x := by
  induction n with
  | zero => simpa using (hasDerivAt_const x (1:ℝ))
  | succ n ih =>
    simp only [pow_succ]
    convert! ih.fun_mul (speed_d x) using 1
    push_cast; ring

lemma factor_d (x : ℝ) : HasDerivAt factor ((4 - exp x ^ 6) * factor x) x := by
  convert! ((hasDerivAt_exp x).fun_pow 4).fun_mul
    ((((hasDerivAt_exp x).fun_pow 6).neg.div_const 6).exp) using 1
  norm_num [factor]; ring

lemma scaled_step {v : ℕ → Fn} (dv : ChainDeriv v) (n : ℕ) (x : ℝ) :
    scaled v (n+1) x = deriv (scaled v n) x +
      (correction n).eval (exp x) * scaled v n x := by
  have h := (((speed_pow x n).fun_mul (factor_d x)).fun_mul
    ((dv n (point x)).comp x (point_d x))).deriv
  rw [show deriv (scaled v n) x = _ from h]
  simp only [scaled,correction,eval_sub,eval_pow,eval_X,eval_C,Function.comp_apply,pow_succ (speed x) n]
  ring

def negligible (x : ℝ) := factor x * (1 + exp x ^ 2)

lemma exp_tail (n : ℕ) :
    Tendsto (fun x => exp x ^ n * negligible x) atTop (𝓝 0) := by
  let p : ℝ[X] := X^n * (X^4 * (1 + X^2))
  have hu := p.tendsto_div_exp_atTop.comp Real.tendsto_exp_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with x
    unfold negligible factor; positivity
  · filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop 6)] with x hx
    have hl : exp x ≤ exp x ^ 6 / 6 := by
      have a := pow_le_pow_right₀ (show 1 ≤ exp x by linarith) (show 2 ≤ (6:ℕ) by decide)
      nlinarith [exp_pos x]
    simp only [Function.comp_apply,p,eval_mul,eval_X,eval_pow,eval_add,eval_one,
      negligible,factor,neg_div,exp_neg]
    rw [show exp x ^ n * (exp x ^ 4 * (exp (exp x ^ 6 / 6))⁻¹ * (1 + exp x ^ 2)) =
        exp x ^ n * (exp x ^ 4 * (1 + exp x ^ 2)) / exp (exp x ^ 6 / 6) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) (exp_le_exp.mpr hl)

lemma negligible_expansion : Expansion negligible (fun _ => 0) := by
  intro n
  have e : remainder negligible (fun _ => 0) n = fun x => exp x ^ n * negligible x := by
    induction n with
    | zero => simp [remainder]
    | succ n ih => funext x; simp [remainder,ih]; ring
  rw [e]
  exact exp_tail n

def realJet (y : ℂ → ℂ) (i : ℕ) (x : ℝ) := (iteratedDeriv i y (x:ℂ)).re

lemma all_diff {y : ℂ → ℂ} (dy : Differentiable ℂ y) (i : ℕ) :
    Differentiable ℂ (iteratedDeriv i y) := by
  induction i with
  | zero => simpa
  | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma chain_realJet {y : ℂ → ℂ} (dy : Differentiable ℂ y) : ChainDeriv (realJet y) := by
  intro i x
  unfold realJet
  rw [iteratedDeriv_succ]
  exact ((all_diff dy i x).hasDerivAt).real_of_complex

lemma smooth_scaled {y : ℂ → ℂ} (dy : Differentiable ℂ y) :
    ContDiff ℝ ∞ (scaled (realJet y) 0) := by
  have hc : ContDiff ℝ ∞ y := (dy.contDiff (n := ∞)).restrict_scalars ℝ
  unfold scaled realJet point factor speed
  simp only [iteratedDeriv_zero,pow_zero,one_mul]
  refine ContDiff.mul (by fun_prop) ?_
  exact Complex.reCLM.contDiff.comp (hc.comp (Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => -(exp x)^2) by fun_prop)))

theorem scaled_independent {y : ℂ → ℂ} (dy : Differentiable ℂ y)
    {P : Row} (h : Expansion (scaled (realJet y) 0) P) (hp : Staircase P) :
    Independent (scaled (realJet y)) := by
  have df := fun i => (smooth_scaled dy).differentiable_iteratedDeriv i (by norm_cast; exact WithTop.coe_lt_top _)
  have chain : ChainDeriv (fun i => iteratedDeriv i (scaled (realJet y) 0)) := by
    intro i x
    dsimp only
    rw [iteratedDeriv_succ]
    exact (df i x).hasDerivAt
  exact (independent h df hp).transform chain (by simp) correction (scaled_step (chain_realJet dy))

end LogScale

namespace P2143
open LogScale

lemma restore {P : Row} (h : Expansion normalized P) :
    Expansion (scaled (realJet (omegaFun 0)) 0) P := by
  have e : scaled (realJet (omegaFun 0)) 0 = fun x => normalized x + negligible x := by
    funext x
    have h2 : exp (2*x) = exp x ^ 2 := by rw [two_mul,exp_add,sq]
    simp only [scaled,realJet,iteratedDeriv_zero,point,factor,pow_zero,one_mul,
      normalized,negligible,h2,Complex.ofReal_neg,← pow_mul]
    norm_num; ring
  rw [e]
  simpa using h.add negligible_expansion
end P2143
