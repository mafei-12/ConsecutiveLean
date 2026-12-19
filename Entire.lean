import LongChain
import Radius
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! An unconditional bound on the order of the reciprocal for all u.
The chain has length at least n/3. The constant in the exponential is coarse. -/
noncomputable section
open Finset PowerSeries FormalMultilinearSeries
open scoped Classical NNReal ENNReal
namespace P2143
open Pattern

def M (t : ℂ) : ℝ := 1 + 3*‖t‖
lemma one_M (t : ℂ) : 1 ≤ M t := by unfold M; simp

lemma R_bound (t : ℂ) (w : Word) (n : ℕ) : ‖R t w n‖ ≤ M t ^ n := by
  have h := one_M t
  have hm : 0 ≤ M t := by linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => rw [R,norm_zero]; positivity
    | m+4 =>
      have ha : ‖act t w (m+4)‖ ≤ ‖t‖ := by
        unfold act; split <;> simp
      have hb : ‖(if m=0 then (1:ℂ) else 0)‖ ≤ M t ^ (m+3) := by
        apply le_trans _ (one_le_pow₀ h); split <;> simp
      have hu (i : ℕ) (hi : i ≤ m+3) : ‖R t w i‖ ≤ M t ^ (m+3) :=
        (ih i (by omega)).trans (pow_le_pow_right₀ h hi)
      rw [R,norm_mul]
      apply le_trans (mul_le_mul ha (norm_add_le _ _) (norm_nonneg _) (norm_nonneg t))
      have hx := (norm_add_le _ _).trans (add_le_add hb (hu (m+2) (by omega)))
      apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hx (hu (m+1) (by omega))) (norm_nonneg t))
      rw [pow_succ _ (m+3)]
      have e : 3 * ‖t‖ ≤ M t := by unfold M; linarith
      nlinarith [mul_le_mul_of_nonneg_left e (pow_nonneg hm (m+3))]

def major (t : ℂ) (r : ℝ) := Real.exp ((1 + M t * r * 2)^3)

lemma local_bound (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (w : Word) (n : ℕ) :
    ‖R t w n‖ * r^n * 2^n ≤
      ∑ s ∈ (range n).powerset, if Increasing w s then (s.card.factorial : ℝ)*major t r else 0 := by
  have hm : 0 ≤ M t := by unfold M; positivity
  have pos : 0 ≤ major t r := (Real.exp_pos _).le
  by_cases h : R t w n = 0
  · rw [h,norm_zero,zero_mul,zero_mul]
    apply sum_nonneg; intros; split <;> positivity
  obtain ⟨s,hs,hsize,hi,_⟩ := witness t w n h
  apply le_trans _ (single_le_sum (f := fun a : Finset ℕ =>
      if Increasing w a then (a.card.factorial : ℝ)*major t r else 0)
      (fun _ _ => by split <;> positivity) (mem_powerset.mpr hs))
  rw [if_pos hi]
  let K := 1 + M t * r * 2
  have hK : 1 ≤ K := by dsimp [K]; exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ M t ^ n * r^n * 2^n := by
      gcongr; exact R_bound t w n
    _ = (M t * r * 2)^n := by simp [mul_pow]
    _ ≤ K ^ n := by gcongr; dsimp [K]; linarith
    _ ≤ K ^ (3*s.card) := pow_le_pow_right₀ hK hsize
    _ ≤ _ := by
      rw [pow_mul, mul_comm (s.card.factorial : ℝ)]
      exact (div_le_iff₀ (by positivity : 0 < (s.card.factorial : ℝ))).mp
        (Real.pow_div_factorial_le_exp (K^3) (by positivity) s.card)

lemma global_bound (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    ‖coeff n (clusters t)‖ * r^n ≤ major t r := by
  have hc := (Real.exp_pos ((1 + M t * r * 2)^3)).le
  change 0 ≤ major t r at hc
  have hs (s : Finset ℕ) (es : s ∈ (range n).powerset) :
      (∑ p : Perm n, if Increasing (word p) s then (s.card.factorial : ℝ)*major t r else 0)
      ≤ (n.factorial : ℝ)*major t r := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hc
    exact_mod_cast increasing_count s (mem_powerset.mp es)
  have hu := sum_le_sum (s := (univ : Finset (Perm n)))
    (fun p _ => local_bound t r hr (word p) n)
  rw [sum_comm] at hu
  have hv := hu.trans (sum_le_sum hs)
  rw [sum_const,card_powerset,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← sum_mul,← sum_mul,mul_comm ((2 : ℝ)^n)] at hv
  have ht := le_of_mul_le_mul_right hv (by positivity)
  rw [clusters,coeff_mk,avg,mean,norm_div,Complex.norm_natCast,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity),mul_comm (major t r)]
  exact (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ht

theorem entire_radius (u : ℂ) :
    (expansion (occurrenceEGF u)⁻¹).radius = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  let p := expansion (occurrenceEGF u)⁻¹
  apply p.le_radius_of_bound (max (max ‖p 0‖ (‖p 1‖ * (r:ℝ))) (major (u-1) r))
  intro n
  change ‖p n‖ * (r:ℝ)^n ≤ _
  match n with
  | 0 => simpa only [pow_zero,mul_one] using
      (le_max_left ‖p 0‖ (‖p 1‖ * (r:ℝ))).trans (le_max_left _ (major (u-1) r))
  | 1 => simpa only [pow_one] using
      (le_max_right ‖p 0‖ (‖p 1‖ * (r:ℝ))).trans (le_max_left _ (major (u-1) r))
  | k+2 =>
    apply le_trans _ (le_max_right _ _)
    simp only [p,expansion,ofScalars_norm,weighted_inverse,map_sub,coeff_one,coeff_X]
    simpa using global_bound (u-1) r r.coe_nonneg (k+2)

end P2143
