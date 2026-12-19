import Iteration

noncomputable section
open Real Set intervalIntegral Filter LogScale
open scoped Topology
namespace P2143.Laplace

def observe (s : ℝ) (f : Fn) := ∫ a in (0:ℝ)..1, weight s a * f a

lemma observe_limit {x t : ℝ} (hx : 0 ≤ x)
    (ht : |t| * (budget x / exp (6*x)) ≤ 1/2) {f : Fn} (hf : Continuous f) :
    Tendsto (fun n => observe (exp (6*x)) (iteratePair (exp (6*x)) t f n)) atTop (𝓝 0) := by
  let s := exp (6*x)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hb := (norm_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (weight_cont s).continuousOn
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  apply squeeze_zero_norm (a := fun n => C * (B * (1/2:ℝ)^n))
  · intro n
    unfold observe
    have h (u : ℝ) (hu : u ∈ uIoc (0:ℝ) 1) :
        ‖weight s u * iteratePair s t f n u‖ ≤ C * (B * (1/2:ℝ)^n) := by
      rw [uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
      rw [norm_mul]
      exact mul_le_mul (hC u hu') (iter_bound hx ht hf hb hB n u hu') (norm_nonneg _)
        ((norm_nonneg _).trans (hC u hu'))
    simpa only [sub_zero,abs_one,mul_one] using
      norm_integral_le_of_norm_le_const (f := fun u => weight s u * iteratePair s t f n u) h
  · simpa only [mul_zero] using (lim.const_mul B).const_mul C

def factor (x : ℝ) := -(exp (2*x))^2

lemma exp_two (x : ℝ) : exp (2*x) = exp x ^ 2 := by rw [two_mul,exp_add,sq]
lemma exp_six (x : ℝ) : exp (6*x) = exp (2*x) ^ 3 := by
  rw [show 6*x = (3:ℕ)*(2*x) by push_cast; ring,exp_nat_mul]

lemma term_form (x : ℝ) (n : ℕ) :
    layerTerm L n x = exp (6*x)^2 * (factor x^n * D (exp (6*x)) n) := by
  unfold layerTerm L factor
  rw [neg_eq_neg_one_mul ((exp (2*x))^2),mul_pow,exp_six,exp_two,pow_add,
    ← pow_mul,← pow_mul,← pow_mul]
  simp only [pow_mul]
  field_simp
  ring

theorem series_solution : ∀ᶠ x in atTop, ∀ f : Fn, Continuous f →
    (∀ a ∈ Icc (0:ℝ) 1, f a = tail (exp (6*x)) 0 a + factor x * pair (exp (6*x)) f a) →
    HasSum (fun k => layerTerm L k x) (exp (6*x)^2 * observe (exp (6*x)) f) := by
  filter_upwards [eventually_ge_atTop 0,budget_small,
    tendsto_exp_atTop.eventually (eventually_ge_atTop 2),uniform_majorant]
    with x hx hb he hm f hf eqn
  let s := exp (6*x)
  let t := factor x
  let R := fun n => s^2 * observe s (iteratePair s t f n)
  have ht : |t| * (budget x / exp (6*x)) ≤ 1/2 := by
    unfold t factor
    rw [abs_neg,abs_of_nonneg (sq_nonneg _),exp_six,exp_two]
    have h : exp x > 0 := exp_pos _
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left he h.le]
  have lim : Tendsto R atTop (𝓝 0) := by
    simpa only [mul_zero] using (observe_limit hx ht hf).const_mul (s^2)
  have diff (n : ℕ) : layerTerm L n x = R n - R (n+1) := by
    have e : observe s (iteratePair s t f n) =
        t^n * D s n + 1 * observe s (iteratePair s t f (n+1)) := by
      apply blend ⟨le_rfl,zero_le_one⟩ ((weight_cont s).mul (tail_continuous s n))
        ((weight_cont s).mul (iter_cont hf (n+1)))
      intro u hu
      change weight s u * iteratePair s t f n u = t^n * (weight s u * tail s n u) +
        1 * (weight s u * iteratePair s t f (n+1) u)
      rw [iter_split hf eqn n u hu]
      ring
    rw [term_form]
    change s^2 * (t^n * D s n) = _ - _
    unfold R
    rw [e]
    ring
  have hs : Summable (fun k => layerTerm L k x) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (by positivity : (0:ℝ) ≤ (exp x)⁻¹) (inv_lt_one_of_one_lt₀ (by linarith : 1 < exp x))).mul_left 9)
    intro i
    simpa only [inv_pow,div_eq_mul_inv] using hm i
  apply hs.hasSum_iff_tendsto_nat.mpr
  simp_rw [diff,Finset.sum_range_sub']
  have hzero : R 0 = s^2 * observe s f := by simp only [R,iteratePair]
  simpa only [sub_zero,hzero] using (tendsto_const_nhds (x := R 0)).sub lim

end P2143.Laplace
