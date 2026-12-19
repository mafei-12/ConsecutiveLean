import Obstruction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! An error class closed under differentiation. A sum of derivatives of
functions tending to zero cannot eventually dominate a positive constant. -/
noncomputable section
open Filter Polynomial Real Finset
open scoped Topology
namespace LogScale

def ErrorAt : ℕ → Fn → Prop
  | 0, f => Tendsto f atTop (𝓝 0)
  | n+1, f => ∃ g : Fn, Differentiable ℝ g ∧ ErrorAt n g ∧
      Tendsto (fun x => f x - deriv g x) atTop (𝓝 0)

variable {n m : ℕ} {f g : Fn}
lemma ErrorAt.liftOne (h : ErrorAt n f) : ErrorAt (n+1) f := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => 0, differentiable_const _, tendsto_const_nhds, ?_⟩
    simpa [ErrorAt] using h
  | succ n ih =>
    obtain ⟨g,d,e,k⟩ := h
    exact ⟨g,d,ih e,k⟩

lemma ErrorAt.lift (h : ErrorAt n f) (e : n ≤ m) : ErrorAt m f := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih.liftOne

lemma ErrorAt.add (h : ErrorAt n f) (k : ErrorAt n g) :
    ErrorAt n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero =>
    simp only [ErrorAt] at *
    simpa using h.add k
  | succ n ih =>
    obtain ⟨a,da,ha,ea⟩ := h
    obtain ⟨b,db,hb,eb⟩ := k
    refine ⟨_,da.add db,ih ha hb,?_⟩
    have e := ea.add eb
    rw [zero_add] at e
    apply e.congr
    intro x
    rw [deriv_add (da x) (db x)]
    ring

lemma ErrorAt.scale (h : ErrorAt n f) (c : ℝ) :
    ErrorAt n (fun x => c * f x) := by
  induction n generalizing f with
  | zero =>
    simp only [ErrorAt] at *
    simpa using h.const_mul c
  | succ n ih =>
    obtain ⟨a,da,ha,ea⟩ := h
    refine ⟨_,da.const_mul c,ih ha,?_⟩
    have e := ea.const_mul c
    rw [mul_zero] at e
    apply e.congr
    intro x
    rw [deriv_const_mul c (da x)]
    ring

lemma ErrorAt.not_positive (h : ErrorAt n f) (a : ℝ) (ha : 0 < a) :
    ¬ ∀ᶠ x in atTop, a ≤ f x := by
  induction n generalizing f a with
  | zero =>
    rw [ErrorAt] at h
    intro he
    obtain ⟨x,hx,hx'⟩ := (he.and (h.eventually (gt_mem_nhds ha))).exists
    exact hx.not_gt hx'
  | succ n ih =>
    obtain ⟨g,d,hg,e⟩ := h
    intro he
    have hhalf : 0 < a/2 := by linarith
    obtain ⟨A,hA⟩ := eventually_atTop.mp (he.and (e.eventually (gt_mem_nhds hhalf)))
    apply ih hg 1 zero_lt_one
    filter_upwards [eventually_ge_atTop (A + (1 - g A)/(a/2)),eventually_gt_atTop A] with y hy hy'
    obtain ⟨c,hc,ec⟩ := exists_deriv_eq_slope g hy' d.continuous.continuousOn d.differentiableOn
    obtain ⟨hc₁,hc₂⟩ := hA c hc.1.le
    have hb : a/2 ≤ (g y - g A)/(y-A) := by rw [← ec]; linarith
    have hl : (1-g A)/(a/2) ≤ y-A := by linarith
    have h1 := (div_le_iff₀ hhalf).mp hl
    have h2 := (le_div_iff₀ (sub_pos.mpr hy')).mp hb
    linarith

def Weak (f : Fn) := ∃ n, ErrorAt n f

lemma weak_of_limit (h : Tendsto f atTop (𝓝 0)) : Weak f := ⟨0,h⟩
lemma Weak.add (h : Weak f) (k : Weak g) : Weak (fun x => f x + g x) := by
  obtain ⟨n,a⟩ := h
  obtain ⟨m,b⟩ := k
  exact ⟨max n m, (a.lift (le_max_left n m)).add (b.lift (le_max_right n m))⟩
lemma Weak.scale (h : Weak f) (c : ℝ) : Weak (fun x => c * f x) := by
  obtain ⟨n,e⟩ := h
  exact ⟨n,e.scale c⟩
lemma Weak.neg (h : Weak f) : Weak (fun x => - f x) := by simpa using h.scale (-1)
lemma Weak.diff (h : Weak f) (d : Differentiable ℝ f) : Weak (deriv f) := by
  obtain ⟨n,e⟩ := h
  exact ⟨n+1,f,d,e,by simp⟩
lemma Weak.not_positive (h : Weak f) (a : ℝ) (ha : 0 < a) :
    ¬ ∀ᶠ x in atTop, a ≤ f x := h.choose_spec.not_positive a ha

lemma Weak.down (h : Weak f) : Weak (fun x => f x / exp x) := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing f with
  | zero =>
    rw [ErrorAt] at hn
    exact weak_of_limit (hn.div_atTop tendsto_exp_atTop)
  | succ n ih =>
    obtain ⟨g,d,hg,e⟩ := hn
    have w := ih hg
    have v := w.diff (d.div Real.differentiable_exp exp_ne_zero)
    have b := (v.add w).add (weak_of_limit (e.div_atTop tendsto_exp_atTop))
    convert! b using 1
    funext x
    rw [show deriv (fun x => g x / exp x) x = _ from
      (((d x).hasDerivAt).div (Real.hasDerivAt_exp x) (exp_ne_zero x)).deriv]
    field_simp
    ring

lemma Weak.poly_zero (p : ℝ[X]) (h : Weak (fun x : ℝ => p.eval x)) : p = 0 := by
  by_cases e : 0 < p.degree
  · rcases le_total 0 p.leadingCoeff with l|l
    · exact (h.not_positive 1 zero_lt_one
        ((p.tendsto_atTop_of_leadingCoeff_nonneg e l).eventually (eventually_ge_atTop 1))).elim
    · apply False.elim
      apply h.neg.not_positive 1 zero_lt_one
      filter_upwards [(p.tendsto_atBot_of_leadingCoeff_nonpos e l).eventually
          (eventually_le_atBot (-1))] with x hx
      linarith
  · have a := eq_C_of_degree_le_zero (not_lt.mp e)
    rw [a] at h ⊢
    simp only [eval_C] at h
    rcases lt_trichotomy 0 (p.coeff 0) with l|l|l
    · exact (h.not_positive _ l (Eventually.of_forall fun _ => le_rfl)).elim
    · rw [← l,map_zero]
    · exact (h.neg.not_positive _ (neg_pos.mpr l) (Eventually.of_forall fun _ => le_rfl)).elim

end LogScale
