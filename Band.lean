import Lower

/-! To get a logarithm per pair, divide the log coordinate into bands.
The constant is positive for each fixed k but need not be uniform in k. -/
noncomputable section
open Real Set intervalIntegral Filter LogScale
open scoped Topology
namespace P2143.Laplace

def band (a x : ℝ) := exp (-(a*x))

lemma band_small {a : ℝ} (ha : 0 < a) : ∀ᶠ x in atTop, band a x ≤ 1/2 := by
  have h : Tendsto (fun x => exp (a*x)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  filter_upwards [h.eventually (eventually_ge_atTop 2)] with x hx
  rw [band,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hx

lemma width_le {x a : ℝ} (hx : 0 ≤ x) (ha : a ≤ 3) : width x ≤ band a x := by
  rw [width,band,exp_le_exp]
  nlinarith

lemma bands {a : ℝ} (ha : 0 < a) : ∀ᶠ x in atTop,
    band a x ≤ band (a/2) x / 2 ∧
    a/4*x ≤ log (band (a/2) x / 2) - log (band a x) := by
  filter_upwards [eventually_ge_atTop (log 2 / (a/4)),eventually_ge_atTop 0] with x hx hx'
  have h := (div_le_iff₀ (by positivity : (0:ℝ)<a/4)).mp hx
  have le : a/4*x ≤ log (band (a/2) x / 2) - log (band a x) := by
    unfold band
    rw [log_div (exp_ne_zero _) (by norm_num),log_exp,log_exp]
    linarith
  refine ⟨?_,le⟩
  exact (log_le_log_iff (show 0 < band a x from exp_pos _) (by unfold band; positivity)).mp
    (by nlinarith [mul_nonneg ha.le hx'])

theorem tail_lower (k : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, ∀ y ∈ Icc 0 (band a x),
      c * x^k / exp (6*x)^(k+1) ≤ tail (exp (6*x)) k y := by
  induction k generalizing a with
  | zero =>
    refine ⟨c₀,c₀_pos,?_⟩
    filter_upwards [eventually_ge_atTop 0,band_small ha] with x hx hb y hy
    simp only [tail,pow_zero,mul_one,Nat.zero_add,pow_one,integral_comp_sub_left (weight (exp (6*x))) 1,sub_self]
    have hw := width_le hx ha'
    apply (edge_lower x).trans
    exact cut le_rfl (exp_pos _).le (by linarith [hy.2]) (weight_cont _)
      (fun u hu => mul_nonneg hu.1 (exp_pos _).le)
  | succ k ih =>
    obtain ⟨c,hc,he⟩ := ih (a := a/2) (by positivity) (by linarith)
    refine ⟨exp (-2)*c*(a/4),by positivity,?_⟩
    filter_upwards [he,bands ha,band_small (show 0 < a/2 by positivity),eventually_ge_atTop 0]
      with x e hband hb hx y hy
    have hsize : 1 ≤ exp (6*x) * band a x ^ 2 := by
      rw [← unit_width x]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le
        (width_le hx ha') _) (exp_pos _).le
    have hh := pair_lower (exp_pos _) (exp_pos _) hsize hband.1 (by linarith : band (a/2) x ≤ 1)
      (tail_continuous (exp (6*x)) k) (fun _ hu => (tail_bound k hx hu).1)
      e (by positivity) hy
    apply le_trans _ hh
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hband.2 (by positivity))
    rw [pow_succ x k,pow_succ _ (k+1)]
    ring

theorem layer_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, c * x^k ≤ L k x := by
  obtain ⟨c,hc,e⟩ := tail_lower k (a := 3) (by norm_num) le_rfl
  refine ⟨c*c₀,mul_pos hc c₀_pos,?_⟩
  filter_upwards [e,eventually_ge_atTop 0] with x he hx
  let s := exp (6*x)
  let A := c * x^k / s^(k+1)
  have ha : 0 ≤ A := by unfold A s; positivity
  have hw : 0 ≤ width x := (exp_pos _).le
  have hw' : width x ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h : A * (c₀/s) ≤ D s k := by
    apply le_trans (mul_le_mul_of_nonneg_left (edge_lower x) ha)
    rw [← integral_const_mul]
    have cc := (weight_cont s).mul (tail_continuous s k)
    apply le_trans _ (cut le_rfl hw hw' cc (by
      intro u hu
      exact mul_nonneg (mul_nonneg hu.1 (exp_pos _).le) (tail_bound k hx hu).1))
    apply integral_mono_on hw ((continuous_const.mul (weight_cont s)).intervalIntegrable _ _)
      (cc.intervalIntegrable _ _)
    intro u hu
    change A * weight s u ≤ weight s u * tail s k u
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (he u hu) (mul_nonneg hu.1 (exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by unfold s; positivity : 0 ≤ s^(k+2)))
  unfold A
  have hs : 0 < s := exp_pos _
  rw [pow_succ s (k+1)]
  field_simp
  exact le_of_eq (by ring)

end P2143.Laplace
