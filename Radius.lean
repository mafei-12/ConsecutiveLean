import Colors
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! A finite Taylor radius and an obstruction to entire continuation of the
actual reciprocal function on a neighbourhood of zero. -/
noncomputable section
open Finset PowerSeries Filter FormalMultilinearSeries
open scoped Classical Topology NNReal ENNReal
namespace Pattern

def expansion (f : PowerSeries ℂ) := ofScalars ℂ (fun n => coeff n f)

theorem reciprocal_norm (n : ℕ) :
    ‖coeff n avoidance⁻¹‖ = (tileCount n : ℝ) / n.factorial := by
  rw [reciprocal_coeff]
  simp [norm_pow]

lemma filter_bound {n} (p : Perm n → Prop) [DecidablePred p] :
    (#{i | p i} : ℕ) ≤ n.factorial := by
  simpa [Perm, Fintype.card_perm] using (card_filter_le (univ : Finset (Perm n)) p)

lemma radius_lower (f : PowerSeries ℂ) (h : ∀ n, ‖coeff n f‖ ≤ 1) :
    1 ≤ (expansion f).radius := by
  have ha : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (expansion f).radius := by
    apply le_radius_of_bound _ 1
    intro n
    simpa only [expansion, ofScalars_norm, NNReal.coe_one,one_pow,mul_one] using h n
  simpa using ha

lemma radius_A : 1 ≤ (expansion avoidance).radius := by
  apply radius_lower
  intro n
  have h : avoidCount n ≤ n.factorial := filter_bound _
  simp only [avoidance,coeff_mk,norm_div,Complex.norm_natCast]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

theorem radius_omega_lower : 1 ≤ (expansion avoidance⁻¹).radius := by
  apply radius_lower
  intro n
  have h : tileCount n ≤ n.factorial := filter_bound _
  rw [reciprocal_norm]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

theorem lower_subsequence (k : ℕ) :
    1 ≤ ‖coeff (8*k+9) avoidance⁻¹‖ * (8:ℝ)^(8*k+9) := by
  rw [reciprocal_norm, div_mul_eq_mul_div, le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast count_bound k

theorem radius_le_eight : (expansion avoidance⁻¹).radius ≤ 8 := by
  by_contra! h
  have he : ((8:ℝ≥0) : ℝ≥0∞) < (expansion avoidance⁻¹).radius := by simpa using h
  have hs := (expansion avoidance⁻¹).summable_norm_mul_pow he
  have ev := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨k,hk⟩ := eventually_atTop.mp ev
  have hu : ‖coeff (8*k+9) avoidance⁻¹‖ * (8:ℝ)^(8*k+9) < 1 := by
    simpa [expansion, ofScalars_norm] using hk (8*k+9) (by omega)
  exact (lower_subsequence k).not_gt hu

def egf (z : ℂ) : ℂ := ∑' n : ℕ, (avoidCount n : ℂ) / n.factorial * z^n

lemma absolute (f : PowerSeries ℂ) {z : ℂ}
    (h : z ∈ Metric.eball 0 (expansion f).radius) :
    Summable (fun n : ℕ => ‖coeff n f * z^n‖) := by
  simpa only [expansion, ofScalars_apply_eq, smul_eq_mul] using
    (expansion f).summable_norm_apply h

lemma product_near :
    ∀ᶠ z : ℂ in 𝓝 0, egf z * (expansion avoidance⁻¹).sum z = 1 := by
  have h1 := Metric.eball_mem_nhds (0:ℂ) (lt_of_lt_of_le zero_lt_one radius_A)
  have h2 := Metric.eball_mem_nhds (0:ℂ) (lt_of_lt_of_le zero_lt_one radius_omega_lower)
  filter_upwards [h1,h2] with z hz hw
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (absolute avoidance hz) (absolute avoidance⁻¹ hw)
  have hh : (expansion avoidance⁻¹).sum z = ∑' n, coeff n avoidance⁻¹ * z^n := by
    simp only [expansion,FormalMultilinearSeries.sum,ofScalars_apply_eq,smul_eq_mul]
  rw [hh, show egf z = ∑' n, coeff n avoidance * z^n by simp only [egf,avoidance,coeff_mk], h]
  have ht (n : ℕ) :
      ∑ ij ∈ antidiagonal n, (coeff ij.1 avoidance * z^ij.1) *
        (coeff ij.2 avoidance⁻¹ * z^ij.2) = coeff n (1 : PowerSeries ℂ) * z^n := by
    have hm : avoidance * avoidance⁻¹ = 1 := by rw [reciprocal,product_eq]
    rw [← hm,coeff_mul,sum_mul]
    apply sum_congr rfl
    intro ij hij
    have e := mem_antidiagonal.mp hij
    rw [← e,pow_add]
    ring
  simp_rw [ht,coeff_one]
  simp

theorem reciprocal_germ :
    HasFPowerSeriesAt (fun z => (egf z)⁻¹) (expansion avoidance⁻¹) 0 := by
  apply ((expansion avoidance⁻¹).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le radius_omega_lower)).hasFPowerSeriesAt.congr
  filter_upwards [product_near] with z hz
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hz)

/-- Negative answer to Elizalde--Noy, Question 7.2, for 264153. -/
theorem no_entire_extension :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ᶠ z in 𝓝 (0:ℂ), f z = (egf z)⁻¹ := by
  rintro ⟨f,hf,he⟩
  have ha := hf.hasFPowerSeriesOnBall 0 (R := 1) zero_lt_one
  have e := ha.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually reciprocal_germ he
  have h := ha.r_le
  rw [e] at h
  have h' := h.trans radius_le_eight
  norm_num at h'

end Pattern
