import Phase

noncomputable section
open Real Set intervalIntegral
namespace P2143.Laplace

lemma full_bound {f : ℝ → ℝ} {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) :
    (∫ u in a..1, f u) ≤ ∫ u in (0:ℝ)..1, f u := by
  have h₁ := hf.mono (Icc_subset_Icc (le_refl _) ha.2)
  have h₂ := hf.mono (Icc_subset_Icc ha.1 (le_refl _))
  rw [← integral_add_adjacent_intervals (h₁.intervalIntegrable_of_Icc ha.1)
    (h₂.intervalIntegrable_of_Icc ha.2)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ha.1
    fun x hx => hp x ⟨hx.1,hx.2.trans ha.2⟩)

lemma major_cont {δ : ℝ} (h : 0 < δ) : ContinuousOn (major δ) (Icc 0 1) := by
  have a : ∀ x ∈ Icc (0:ℝ) 1, x + δ ≠ 0 := fun _ hx =>
    (add_pos_of_nonneg_of_pos hx.1 h).ne'
  have b : ∀ x ∈ Icc (0:ℝ) 1, 1-x+δ ≠ 0 := fun _ hx =>
    (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx.2) h).ne'
  unfold major
  exact (continuousOn_const.div (by fun_prop) a).add (continuousOn_const.div (by fun_prop) b)

lemma major_int {δ : ℝ} (h : 0 < δ) :
    (∫ u in (0:ℝ)..1, major δ u) = 2*(log (1+δ) - log δ) := by
  let F := fun u : ℝ => log (u+δ) - log (1-u+δ)
  have d (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : HasDerivAt F (major δ u) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have a := add_pos_of_nonneg_of_pos hu.1 h
    have b := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2) h
    convert! (((hasDerivAt_id' u).add_const δ).log a.ne').fun_sub
      (((((hasDerivAt_id' u).const_sub 1).add_const δ)).log b.ne') using 1
    unfold major
    ring
  rw [integral_eq_sub_of_hasDerivAt d ((major_cont h).intervalIntegrable_of_Icc zero_le_one)]
  simp [F]; ring

def inner (s : ℝ) (f : ℝ → ℝ) (u : ℝ) := ∫ v in u..1, K s u v * f v
def pair (s : ℝ) (f : ℝ → ℝ) (a : ℝ) := ∫ u in a..1, inner s f u

lemma tail_cont {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun u => ∫ v in u..1, f v) := by
  simp_rw [integral_symm (1:ℝ)]
  exact (continuous_primitive (μ := MeasureTheory.volume) hf.intervalIntegrable 1).neg

lemma inner_cont (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (inner s f) := by
  have h : inner s f = fun u => exp (s * phase u) *
      ∫ v in u..1, exp (-s * phase v) * f v := by
    funext u
    rw [inner,← integral_const_mul]
    apply integral_congr
    intro v _
    dsimp only
    rw [K,← mul_assoc,← exp_add]
    ring_nf
  rw [h]
  exact Continuous.mul (by fun_prop) (tail_cont (by fun_prop))

def budget (x : ℝ) := 24 * exp 1 * (1+3*x)

lemma pair_bound {x a B : ℝ} (hx : 0 ≤ x) (ha : a ∈ Icc (0:ℝ) 1) (hb : 0 ≤ B)
    {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ v ∈ Icc (0:ℝ) 1, f v ∈ Icc 0 B) :
    pair (exp (6*x)) f a ∈ Icc 0 (B * (budget x / exp (6*x))) := by
  let s := exp (6*x)
  let δ := exp (-(3*x))
  have hs : 0 < s := exp_pos _
  have hd : 0 < δ := exp_pos _
  have he : s*δ^2 = 1 := by
    unfold s δ
    rw [sq,← exp_add,← exp_add,show 6*x + (-(3*x) + -(3*x)) = 0 by ring,exp_zero]
  have hi (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ inner s f u :=
    intervalIntegral.integral_nonneg hu.2 fun v hv =>
      mul_nonneg (exp_pos _).le (h v ⟨hu.1.trans hv.1,hv.2⟩).1
  refine ⟨intervalIntegral.integral_nonneg ha.2
    (fun u hu => hi u ⟨ha.1.trans hu.1,hu.2⟩),?_⟩
  let A := B * (12 * exp 1 / s)
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    pair s f a ≤ ∫ u in (0:ℝ)..1, inner s f u := full_bound ha (inner_cont s hc).continuousOn hi
    _ ≤ ∫ u in (0:ℝ)..1, A * major δ u := by
      apply integral_mono_on zero_le_one ((inner_cont s hc).intervalIntegrable _ _)
        ((continuousOn_const.mul (major_cont hd)).intervalIntegrable_of_Icc zero_le_one)
      intro u hu
      calc
        inner s f u ≤ ∫ v in u..1, B * K s u v := by
          apply integral_mono_on hu.2 (((K_cont s u).mul hc).intervalIntegrable _ _)
            ((continuous_const.mul (K_cont s u)).intervalIntegrable _ _)
          intro v hv
          simp only [Pi.mul_apply]
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (h v ⟨hu.1.trans hv.1,hv.2⟩).2 (exp_pos _).le
        _ ≤ _ := by
          simp only [Pi.mul_apply,integral_const_mul,mul_assoc]
          exact mul_le_mul_of_nonneg_left (inner_bound hs hd he hu) hb
    _ ≤ A * (2 * (1+3*x)) := by
      rw [integral_const_mul,major_int hd]
      have hle : δ ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hlog : log δ = -(3*x) := log_exp _
      apply mul_le_mul_of_nonneg_left _ hA
      linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+δ)]
    _ = B * (budget x / s) := by unfold A budget; ring

end P2143.Laplace
