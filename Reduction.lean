import Holonomic

/-! The remaining hypotheses concern only values on the negative real axis. -/
noncomputable section
open Filter Polynomial Real LogScale
open scoped ComplexConjugate
namespace P2143

lemma R_real (w : Pattern.Word) (n : ℕ) : conj (R (-1) w n) = R (-1) w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => simp [R]
    | m+4 =>
      rw [R,map_mul,map_add,map_add,ih (m+2) (by omega),ih (m+1) (by omega)]
      simp [act,apply_ite (conj : ℂ →+* ℂ)]

lemma omega_real : RealAxis (omegaFun 0) := by
  intro x
  apply Complex.conj_eq_iff_re.mp
  rw [omega_formula,map_sub,map_sub,Complex.conj_tsum]
  simp [piece,clusters,PowerSeries.coeff_mk,avg,Pattern.mean,map_sum,R_real]

/-- The real-axis expansion alone suffices. The putative differential
equation may have arbitrary complex polynomial coefficients. -/
theorem not_dfinite_of_expansion {P : Row} (h : Expansion normalized P) (hp : Staircase P) :
    ¬ DFiniteAtZero (omegaFun 0) :=
  not_dfinite (entire 0) omega_real (restore h) hp

theorem not_dfinite_of_layers (U : ℕ → ℕ → ℝ[X]) (bounds : LayerBounds U)
    (analytic_input : Expansion normalized (grouped U)) :
    ¬ DFiniteAtZero (omegaFun 0) := by
  apply not_dfinite_of_expansion analytic_input
  refine ⟨lower_layers bounds,?_⟩
  intro k
  rw [leading_log bounds]
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero k)

end P2143
