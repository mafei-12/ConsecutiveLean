import Germ
import Obstruction

/-! Conditional bridge only. This file does NOT postulate the Mellin expansion.
The two unrestricted conclusions for 2143 are in Germ and Growth. -/
noncomputable section
open Real Finset Polynomial LogScale
namespace P2143

/-- The real normalized function for avoidance, with r = exp(2x). -/
def normalized (x : ℝ) : ℝ :=
  let r := exp (2*x)
  r^2 * exp (-(r^3)/6) * ((omegaFun 0 (-(r:ℂ))).re - 1 - r)

/-- U k j is the polynomial multiplying exp(-(2k+3j)x) in layer k. -/
def grouped (U : ℕ → ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), if 2*i+3*j = n then U i j else 0

def LayerBounds (U : ℕ → ℕ → ℝ[X]) : Prop :=
  (∀ i j k, i < k → (U i j).coeff k = 0) ∧
  ∀ i, (U i 0).coeff i = (-6:ℝ)^i / i.factorial

lemma lower_layers {U : ℕ → ℕ → ℝ[X]} (hu : LayerBounds U)
    (n k : ℕ) (hn : n < 2*k) : (grouped U n).coeff k = 0 := by
  simp only [grouped,finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  split
  · exact hu.1 i j k (by omega)
  · exact coeff_zero _

lemma leading_log {U : ℕ → ℕ → ℝ[X]} (hu : LayerBounds U) (k : ℕ) :
    (grouped U (2*k)).coeff k = (-6:ℝ)^k / k.factorial := by
  simp only [grouped,finsetSum_coeff]
  rw [sum_eq_single_of_mem k (by rw [mem_range]; omega) (by
    intro i _ e
    apply sum_eq_zero
    intro j _
    split
    · exact hu.1 i j k (by omega)
    · exact coeff_zero _)]
  rw [sum_eq_single_of_mem 0 (by simp) (by
    intro j _ e
    rw [if_neg (by omega),coeff_zero])]
  simpa using hu.2 k

/-- The analytic hypothesis for all derivative orders remains to be proved. -/
theorem conditional_obstruction (U : ℕ → ℕ → ℝ[X]) (bounds : LayerBounds U)
    (analytic_input : SmoothExpansion normalized (grouped U))
    (B : ℕ → ℝ[X]) (d : ℕ) (hB : B 0 ≠ 0) :
    ¬ Equation normalized B d := by
  apply obstruction analytic_input (lower_layers bounds) _ B d hB
  intro k
  rw [leading_log bounds]
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero k)

end P2143
