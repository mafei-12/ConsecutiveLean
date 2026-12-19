import Resolvent
import Leading

/-! Backward form of the two-state propagation system. -/
noncomputable section
open Real Set intervalIntegral Filter LogScale
open scoped Topology
namespace P2143.Laplace

structure System (s t : ℝ) (V W : Fn) : Prop where
  cont : Continuous V
  stopV : V 1 = 0
  stopW : W 1 = 0
  dV : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt V (-(1-u) - s * density u * V u - W u) u
  dW : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt W (-t * V u) u

def scale (s u : ℝ) := exp (-s * (1/6-phase u))
def scaled (s : ℝ) (V : Fn) (u : ℝ) := scale s u * V u

lemma scaled_cont {s : ℝ} {V : Fn} (h : Continuous V) : Continuous (scaled s V) := by
  exact (show Continuous (scale s) by unfold scale; fun_prop).mul h

lemma scale_deriv (s u : ℝ) : HasDerivAt (scale s) (scale s u * (s * density u)) u := by
  have hp : HasDerivAt phase (density u) u := by
    convert! ((((hasDerivAt_id' u).fun_pow 2).div_const 2).sub
      (((hasDerivAt_id' u).fun_pow 3).div_const 3)) using 1
    norm_num [density]
    ring
  convert! (((hp.const_sub (1/6)).const_mul (-s)).exp) using 1
  unfold scale
  ring

variable {s t : ℝ} {V W : Fn}

lemma System.eliminate (sys : System s t V W) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    scale s u * W u = t * inner s (scaled s V) u := by
  have h := integral_eq_sub_of_hasDerivAt (a := u) (b := 1) (f := W)
    (f' := fun v => -t * V v) (fun v hv => by
      rw [uIcc_of_le hu.2] at hv
      exact sys.dW v ⟨hu.1.trans hv.1,hv.2⟩)
    ((continuous_const.mul sys.cont).intervalIntegrable _ _)
  rw [integral_const_mul,sys.stopW] at h
  have he : W u = t * (∫ v in u..1, V v) := by linarith
  have hk (v : ℝ) : K s u v * scaled s V v = scale s u * V v := by
    unfold K scaled scale
    rw [← mul_assoc,← exp_add]
    congr 2
    ring
  rw [he,inner]
  simp_rw [hk,integral_const_mul]
  ring

lemma System.fixed (sys : System s t V W) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    scaled s V a = tail s 0 a + t * pair s (scaled s V) a := by
  let g := fun u => weight s (1-u)
  let k := inner s (scaled s V)
  have hg : Continuous g := by unfold g; fun_prop
  have hk : Continuous k := inner_cont _ (scaled_cont sys.cont)
  have hd (u : ℝ) (hu : u ∈ uIcc a 1) :
      HasDerivAt (fun v => -scaled s V v) (g u + t * k u) u := by
    rw [uIcc_of_le ha.2] at hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hu.1,hu.2⟩
    convert! ((scale_deriv s u).mul (sys.dV u hu')).neg using 1
    unfold g k weight
    rw [← sys.eliminate hu',reflected]
    unfold scale
    ring
  have h := integral_eq_sub_of_hasDerivAt (f' := fun u => g u + t * k u) hd
    ((hg.add (continuous_const.mul hk)).intervalIntegrable _ _)
  rw [integral_add (f := g) (g := fun u => t * k u) (hg.intervalIntegrable _ _) ((continuous_const.mul hk).intervalIntegrable _ _),
    integral_const_mul,show scaled s V 1 = 0 by simp [scaled,sys.stopV],neg_zero,zero_sub,neg_neg] at h
  rw [tail,pair]
  exact h.symm

def Representation (x : ℝ) : Prop :=
  ∃ V W : Fn, System (exp (6*x)) (factor x) V W ∧
    (omegaFun 0 (-(exp (2*x):ℂ))).re = 1 + exp (2*x) +
      exp (2*x)^4 * (∫ a in (0:ℝ)..1, a * V a)

lemma scaled_observe (s : ℝ) (V : Fn) :
    observe s (scaled s V) = exp (-s/6) * (∫ a in (0:ℝ)..1, a * V a) := by
  rw [observe,← integral_const_mul]
  apply integral_congr
  intro a _
  unfold weight scaled scale
  dsimp only
  rw [mul_comm (exp (-s * (1/6-phase a))),mul_mul_mul_comm,← exp_add]
  rw [show -s * phase a + -s * (1/6-phase a) = -s/6 by ring]
  ring

theorem layer_identity (h : ∀ᶠ x in atTop, Representation x) :
    ∀ᶠ x in atTop, HasSum (fun k => layerTerm L k x) (normalized x) := by
  filter_upwards [h,series_solution] with x hr e
  obtain ⟨V,W,sys,eq⟩ := hr
  have aux := e _ (scaled_cont sys.cont) sys.fixed
  rw [scaled_observe] at aux
  convert! aux using 1
  unfold normalized
  dsimp only
  rw [eq,exp_six]
  ring

theorem reduction_system (V : ℕ → Row)
    (rep : ∀ᶠ x in atTop, Representation x)
    (fixed : ∀ k, Expansion (L k) (V k))
    (degree : ∀ k j m, k < m → (V k j).coeff m = 0) :
    ¬ DFiniteAtZero (omegaFun 0) :=
  reduction_value_only V (layer_identity rep) fixed degree

end P2143.Laplace
