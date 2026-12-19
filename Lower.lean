import Layers

/-! Positive lower bounds without Mellin inversion. -/
noncomputable section
open Real Set intervalIntegral Filter LogScale
open scoped Topology
namespace P2143.Laplace

lemma cut {a b c d : ℝ} {f : Fn} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hf : Continuous f) (hn : ∀ x ∈ Icc a d, 0 ≤ f x) :
    (∫ x in b..c, f x) ≤ ∫ x in a..d, f x := by
  have i : ∀ u v, IntervalIntegrable f MeasureTheory.volume u v := hf.intervalIntegrable
  rw [← integral_add_adjacent_intervals (i a b) (i b d),
      ← integral_add_adjacent_intervals (i b c) (i c d)]
  exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hcd fun x hx =>
    hn x ⟨hab.trans (hbc.trans hx.1),hx.2⟩)).trans
      (le_add_of_nonneg_left (intervalIntegral.integral_nonneg hab fun x hx =>
        hn x ⟨hx.1,hx.2.trans (hbc.trans hcd)⟩))

def width (x : ℝ) := exp (-(3*x))
def c₀ := exp (-1)/2
lemma c₀_pos : 0 < c₀ := by unfold c₀; positivity

lemma unit_width (x : ℝ) : exp (6*x) * width x ^ 2 = 1 := by
  unfold width
  rw [sq,← exp_add,← exp_add,show 6*x + (-(3*x) + -(3*x)) = 0 by ring,exp_zero]

lemma edge_lower (x : ℝ) :
    c₀ / exp (6*x) ≤ ∫ u in (0:ℝ)..width x, weight (exp (6*x)) u := by
  have hw : 0 < width x := exp_pos _
  have h : (∫ u in (0:ℝ)..width x, u * exp (-1)) ≤
      ∫ u in (0:ℝ)..width x, weight (exp (6*x)) u := by
    apply integral_mono_on hw.le ((show Continuous fun u : ℝ => u * exp (-1) by
      fun_prop).intervalIntegrable _ _) ((weight_cont _).intervalIntegrable _ _)
    intro u hu
    have ha : phase u ≤ width x ^ 2 := by
      unfold phase
      nlinarith [hu.1,hu.2,pow_nonneg hu.1 3]
    have hb := mul_le_mul_of_nonneg_left ha (exp_pos (6*x)).le
    rw [unit_width] at hb
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hu.1
  refine le_trans (le_of_eq ?_) h
  rw [intervalIntegral.integral_mul_const,integral_id]
  unfold c₀
  field_simp
  simpa only [zero_pow (by decide : 2 ≠ 0),sub_zero] using (unit_width x).symm

lemma phase_upper {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hle : v ≤ 2*u) :
    phase v - phase u ≤ 2*u*(v-u) := by
  have h3 := pow_le_pow_left₀ hu hv 3
  have h2 := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hle)
  unfold phase
  nlinarith

/-- Use one interval of length 1/(s u) starting at u. -/
lemma inner_lower {s u b A : ℝ} {f : Fn}
    (hs : 0 < s) (hu : 0 < u) (hsize : 1 ≤ s * u^2)
    (hb : 2*u ≤ b) (hb1 : b ≤ 1) (hc : Continuous f)
    (hf : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ f v)
    (hl : ∀ v ∈ Icc (0:ℝ) b, A ≤ f v) (hA : 0 ≤ A) :
    (exp (-2) * A / s) * (1/u) ≤ inner s f u := by
  let t := u + 1/(s*u)
  have ht : u ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : t ≤ 2*u := by
    have a : 1/(s*u) ≤ u := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    unfold t; linarith
  have e (v : ℝ) (hv : v ∈ Icc u t) : -2 ≤ -s * (phase v - phase u) := by
    have hc' := mul_le_mul_of_nonneg_left (phase_upper hu.le hv.1 (hv.2.trans ht')) hs.le
    have hg : v-u ≤ 1/(s*u) := by unfold t at hv; linarith [hv.2]
    have he := (le_div_iff₀ (by positivity : 0 < s*u)).mp hg
    nlinarith
  have cg : Continuous (fun v => K s u v * f v) := (K_cont s u).mul hc
  calc
    _ = ∫ _ in u..t, exp (-2) * A := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold t; ring
    _ ≤ ∫ v in u..t, K s u v * f v := by
      apply integral_mono_on ht intervalIntegrable_const (cg.intervalIntegrable _ _)
      intro v hv
      exact mul_le_mul (exp_le_exp.mpr (e v hv))
        (hl v ⟨hu.le.trans hv.1,hv.2.trans (ht'.trans hb)⟩) hA (exp_pos _).le
    _ ≤ _ := cut le_rfl ht (ht'.trans (hb.trans hb1)) cg
      (fun v hv => mul_nonneg (exp_pos _).le (hf v ⟨hu.le.trans hv.1,hv.2⟩))

lemma pair_lower {s a b A : ℝ} {f : Fn}
    (hs : 0 < s) (ha : 0 < a) (hsize : 1 ≤ s*a^2)
    (hab : a ≤ b/2) (hb : b ≤ 1) (hc : Continuous f)
    (hf : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ f v)
    (hl : ∀ v ∈ Icc (0:ℝ) b, A ≤ f v) (hA : 0 ≤ A)
    {y : ℝ} (hy : y ∈ Icc 0 a) :
    exp (-2)*A/s * (log (b/2)-log a) ≤ pair s f y := by
  have ci : ContinuousOn (fun u => 1/u) (Icc a (b/2)) :=
    continuousOn_const.div continuousOn_id (fun _ h => (ha.trans_le h.1).ne')
  have dt (u : ℝ) (h : u ∈ uIcc a (b/2)) : HasDerivAt log (1/u) u := by
    rw [uIcc_of_le hab] at h
    simpa using ((hasDerivAt_id' u).log (ha.trans_le h.1).ne')
  rw [← integral_eq_sub_of_hasDerivAt dt (ci.intervalIntegrable_of_Icc hab),← integral_const_mul]
  apply le_trans _ (cut hy.2 hab (by linarith : b/2 ≤ 1) (inner_cont s hc) (by
    intro u hu
    exact intervalIntegral.integral_nonneg hu.2 fun v hv =>
      mul_nonneg (exp_pos _).le (hf v ⟨hy.1.trans (hu.1.trans hv.1),hv.2⟩)))
  apply integral_mono_on hab ((continuousOn_const.mul ci).intervalIntegrable_of_Icc hab)
    ((inner_cont s hc).intervalIntegrable _ _)
  intro u hu
  exact inner_lower hs (ha.trans_le hu.1)
    (hsize.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hu.1 2) hs.le))
    (by linarith [hu.2]) hb hc hf hl hA

end P2143.Laplace
