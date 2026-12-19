import Resum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Quantitative real-axis Laplace bounds. We deliberately use a larger
constant than the sharp leading coefficient of the pair integral. -/
noncomputable section
open Real Set MeasureTheory intervalIntegral
namespace P2143.Laplace

def phase (u : ℝ) : ℝ := u^2/2 - u^3/3
def density (u : ℝ) := u*(1-u)
def weight (s u : ℝ) := u * exp (-s * phase u)
def K (s u v : ℝ) := exp (-s * (phase v - phase u))

@[fun_prop] lemma phase_cont : Continuous phase := by unfold phase; fun_prop
@[fun_prop] lemma weight_cont (s) : Continuous (weight s) := by unfold weight; fun_prop
@[fun_prop] lemma K_cont (s u) : Continuous (K s u) := by unfold K; fun_prop

lemma endpoint {s : ℝ} (hs : 0 < s) :
    (∫ u in (0:ℝ)..1, weight s u) ≤ 3/s := by
  let g := fun u : ℝ => u * exp (-s * u^2 / 6)
  have a : (∫ u in (0:ℝ)..1, weight s u) ≤ ∫ u in (0:ℝ)..1, g u := by
    apply integral_mono_on zero_le_one ((weight_cont s).intervalIntegrable _ _)
      ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)
    intro u hu
    have le : u^2/6 ≤ phase u := by
      unfold phase
      nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu.2)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left le hs.le])) hu.1
  refine a.trans ?_
  let G := fun u : ℝ => -(3/s) * exp (-s * u^2 / 6)
  have hd (u : ℝ) : HasDerivAt G (g u) u := by
    convert! (((((hasDerivAt_id' u).fun_pow 2).const_mul (-s)).div_const 6).exp).const_mul
      (-(3/s)) using 1
    norm_num [g]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (f := G) (fun u _ => hd u)
    ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)]
  have G0 : G 0 = -(3/s) := by simp [G]
  have G1 : G 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (exp_pos _).le
  rw [G0]; linarith

lemma phase_gap {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    density u * (v-u)/2 ≤ phase v - phase u ∧ (v-u)^2/6 ≤ phase v - phase u := by
  have a := sub_nonneg.mpr hv
  have b := sub_nonneg.mpr huv
  have h := mul_nonneg (mul_nonneg hu a) b
  have h1 := mul_nonneg hu (sq_nonneg (v-u))
  have h2 := mul_nonneg a (sq_nonneg (v-u))
  have h3 := pow_nonneg b 3
  unfold density phase
  constructor <;> nlinarith

lemma line_bound {s δ u v : ℝ} (hs : 0 < s) (he : s * δ^2 = 1)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    K s u v ≤ exp 1 * exp (-(s * (density u + δ) / 12) * (v-u)) := by
  obtain ⟨a,b⟩ := phase_gap hu hv huv
  have e : (density u + δ)*(v-u) ≤ 12 * (phase v - phase u) + δ^2 := by
    nlinarith [sq_nonneg (δ-(v-u)),sq_nonneg δ,sq_nonneg (v-u)]
  rw [K,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left e hs.le]

lemma linear_integral {t u : ℝ} (ht : 0 < t) :
    (∫ v in u..1, exp (-t*(v-u))) ≤ 1/t := by
  let F := fun v : ℝ => -(1/t) * exp (-t*(v-u))
  have d (v : ℝ) : HasDerivAt F (exp (-t*(v-u))) v := by
    convert! ((((hasDerivAt_id' v).sub_const u).const_mul (-t)).exp).const_mul (-(1/t)) using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (f := F) (fun v _ => d v)
    ((show Continuous fun v => exp (-t*(v-u)) by fun_prop).intervalIntegrable _ _)]
  have F0 : F u = -(1/t) := by simp [F]
  have F1 : F 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (exp_pos _).le
  rw [F0]; linarith

def major (δ u : ℝ) := 1/(u+δ) + 1/(1-u+δ)

lemma density_pos {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ density u :=
  mul_nonneg hu.1 (sub_nonneg.mpr hu.2)

lemma density_major {δ u : ℝ} (hδ : 0 < δ) (hu : u ∈ Icc (0:ℝ) 1) :
    1/(density u+δ) ≤ major δ u := by
  have h₁ := add_pos_of_nonneg_of_pos hu.1 hδ
  have h₂ := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2) hδ
  have h₃ := add_pos_of_nonneg_of_pos (density_pos hu) hδ
  have h := mul_nonneg hδ.le (density_pos hu)
  unfold major
  field_simp
  unfold density at *
  nlinarith [sq_nonneg δ]

lemma inner_bound {s δ u : ℝ} (hs : 0 < s) (hδ : 0 < δ) (he : s*δ^2 = 1)
    (hu : u ∈ Icc (0:ℝ) 1) :
    (∫ v in u..1, K s u v) ≤ (12*exp 1/s) * major δ u := by
  let t := s * (density u + δ) / 12
  have h := add_pos_of_nonneg_of_pos (density_pos hu) hδ
  have ht : 0 < t := by unfold t; positivity
  calc
    _ ≤ ∫ v in u..1, exp 1 * exp (-t*(v-u)) := by
      apply integral_mono_on hu.2 ((K_cont s u).intervalIntegrable _ _)
        ((show Continuous fun v => exp 1 * exp (-t*(v-u)) by fun_prop).intervalIntegrable _ _)
      exact fun v hv => line_bound hs he hu.1 hv.2 hv.1
    _ ≤ exp 1 * (1/t) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (linear_integral ht) (exp_pos _).le
    _ = (12*exp 1/s) * (1/(density u+δ)) := by unfold t; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (density_major hδ hu) (by positivity)

end P2143.Laplace
