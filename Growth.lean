import Entire

noncomputable section
open PowerSeries FormalMultilinearSeries
open scoped Classical NNReal ENNReal
namespace P2143
open Pattern

def omegaFun (u : ℂ) : ℂ → ℂ := (expansion (occurrenceEGF u)⁻¹).sum

theorem entire (u : ℂ) : Differentiable ℂ (omegaFun u) := by
  intro z
  have h := (expansion (occurrenceEGF u)⁻¹).hasFPowerSeriesOnBall
    (by rw [entire_radius]; exact ENNReal.zero_lt_top)
  have a : z ∈ Metric.eball (0:ℂ) (expansion (occurrenceEGF u)⁻¹).radius := by
    rw [entire_radius]; simp
  exact (h.analyticAt_of_mem a).differentiableAt

def piece (t z : ℂ) (n : ℕ) : ℂ := coeff n (clusters t) * z^n

lemma major_piece (t z : ℂ) (n : ℕ) :
    ‖piece t z n‖ ≤ major t (2*‖z‖) * (1/2:ℝ)^n := by
  have h := global_bound t (2*‖z‖) (by positivity) n
  rw [piece,norm_mul,norm_pow,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [mul_pow] at h
  convert! h using 1
  ring

lemma major_sum (t z : ℂ) : HasSum (fun n : ℕ => major t (2*‖z‖) * (1/2:ℝ)^n)
    (2*major t (2*‖z‖)) := by
  convert! (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_left (major t (2*‖z‖)) using 1
  ring

lemma piece_summable (t z : ℂ) : Summable (fun n => ‖piece t z n‖) :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (major_piece t z) (major_sum t z).summable

lemma omega_formula (u z : ℂ) : omegaFun u z = 1 - z - ∑' n, piece (u-1) z n := by
  have e : HasSum (fun n : ℕ => coeff n (occurrenceEGF u)⁻¹ * z^n)
      (1 - z - ∑' n, piece (u-1) z n) := by
    have h := ((hasSum_ite_eq (0:ℕ) (1:ℂ)).sub (hasSum_ite_eq (1:ℕ) z)).sub
      (piece_summable (u-1) z).of_norm.hasSum
    convert! h using 1
    funext n
    rw [weighted_inverse,map_sub,map_sub,coeff_one,coeff_X]
    unfold piece
    by_cases a : n = 0
    · subst n; simp
    by_cases b : n = 1
    · subst n; simp; ring
    simp [a,b]
  simpa only [omegaFun,expansion,FormalMultilinearSeries.sum,ofScalars_apply_eq,smul_eq_mul]
    using e.tsum_eq

/-- A global cubic exponential upper bound, uniform in the direction of z. -/
theorem cubic_bound (u z : ℂ) :
    ‖omegaFun u z‖ ≤ 1 + ‖z‖ + 2*Real.exp ((1 + (1 + 3*‖u-1‖) * (2*‖z‖) * 2)^3) := by
  rw [omega_formula]
  apply le_trans (norm_sub_le _ _)
  apply add_le_add
  · simpa using norm_sub_le (1:ℂ) z
  · apply le_trans (norm_tsum_le_tsum_norm (piece_summable (u-1) z))
    exact hasSum_le (major_piece (u-1) z) (piece_summable (u-1) z).hasSum (major_sum (u-1) z)
end P2143
