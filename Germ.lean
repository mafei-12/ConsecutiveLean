import Growth

noncomputable section
open Finset PowerSeries FormalMultilinearSeries
open scoped Classical NNReal ENNReal Topology
namespace P2143
open Pattern

def labelled (u z : ℂ) : ℂ :=
  ∑' n : ℕ, ((∑ p : Perm n, u ^ hits (word p) n) / n.factorial) * z^n

lemma labelled_pos (u : ℂ) : 0 < (expansion (occurrenceEGF u)).radius := by
  let K : ℝ≥0 := 1 + ‖u‖₊
  have hK : 1 ≤ (K : ℝ) := by simp [K]
  have kp : 0 < K := by unfold K; positivity
  refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ↑(K⁻¹) by positivity) ?_
  apply le_radius_of_bound _ 1
  intro n
  have h (p : Perm n) : ‖u ^ hits (word p) n‖ ≤ (K : ℝ)^n := by
    have hs : hits (word p) n ≤ n := by
      simpa [hits] using card_filter_le (range n) (fun m => Ends (word p) (m+1))
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (show ‖u‖ ≤ (K:ℝ) by simp [K]) _).trans
      (pow_le_pow_right₀ hK hs)
  have ht := (norm_sum_le _ _).trans (sum_le_sum (s := (univ : Finset (Perm n))) (fun p _ => h p))
  simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at ht
  simp only [expansion,ofScalars_norm,occurrenceEGF,coeff_mk,norm_div,Complex.norm_natCast,
    NNReal.coe_inv,inv_pow,← div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity),one_mul,div_le_iff₀ (by positivity),mul_comm]
  exact ht

theorem actual_inverse (u : ℂ) : ∀ᶠ z : ℂ in 𝓝 0, omegaFun u z = (labelled u z)⁻¹ := by
  have h1 := Metric.eball_mem_nhds (0:ℂ) (labelled_pos u)
  filter_upwards [h1] with z hz
  apply eq_inv_of_mul_eq_one_left
  let a := occurrenceEGF u
  have hw : z ∈ Metric.eball (0:ℂ) (expansion a⁻¹).radius := by rw [entire_radius]; simp
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (absolute a⁻¹ hw) (absolute a hz)
  have hh : omegaFun u z = ∑' n, coeff n a⁻¹ * z^n := by
    simp only [omegaFun,a,expansion,FormalMultilinearSeries.sum,ofScalars_apply_eq,smul_eq_mul]
  rw [hh, show labelled u z = ∑' n, coeff n a * z^n by
    simp only [a,labelled,occurrenceEGF,coeff_mk], h]
  have hm : a⁻¹ * a = 1 := by
    have e : a = series (u-1) := by
      ext n; simp only [a,occurrenceEGF, series, coeff_mk, avg, mean, weight]
    rw [e,inverse,mul_comm,product]
  have ht (n : ℕ) :
      ∑ ij ∈ antidiagonal n, (coeff ij.1 a⁻¹ * z^ij.1) * (coeff ij.2 a * z^ij.2)
        = coeff n (1 : PowerSeries ℂ) * z^n := by
    rw [← hm,coeff_mul,sum_mul]
    apply sum_congr rfl
    intro ij hij
    rw [← mem_antidiagonal.mp hij,pow_add]
    ring
  simp_rw [ht,coeff_one]
  simp

end P2143
