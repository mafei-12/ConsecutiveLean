import Layers

/-! Convergence of the successive substitutions for the Volterra equation. -/
noncomputable section
open Real Set intervalIntegral Filter LogScale
open scoped Topology
namespace P2143.Laplace

lemma blend {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) {f g h : Fn} {c d : ℝ}
    (hg : Continuous g) (hh : Continuous h)
    (e : ∀ u ∈ Icc a 1, f u = c * g u + d * h u) :
    (∫ u in a..1, f u) = c * (∫ u in a..1, g u) + d * (∫ u in a..1, h u) := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add (f := fun x => c * g x) (g := fun x => d * h x)
    ((continuous_const.mul hg).intervalIntegrable _ _)
    ((continuous_const.mul hh).intervalIntegrable _ _)]
  apply integral_congr
  rw [uIcc_of_le ha.2]
  exact e

lemma pair_blend {s a c d : ℝ} (ha : a ∈ Icc (0:ℝ) 1) {f g h : Fn}
    (hg : Continuous g) (hh : Continuous h)
    (e : ∀ u ∈ Icc (0:ℝ) 1, f u = c * g u + d * h u) :
    pair s f a = c * pair s g a + d * pair s h a := by
  apply blend ha (inner_cont s hg) (inner_cont s hh)
  intro u hu
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hu.1,hu.2⟩
  apply blend hu' ((K_cont s u).mul hg) ((K_cont s u).mul hh)
  intro v hv
  change K s u v * f v = c * (K s u v * g v) + d * (K s u v * h v)
  rw [e v ⟨hu'.1.trans hv.1,hv.2⟩]
  ring

lemma pair_abs {s a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) {f : Fn} (hf : Continuous f) :
    |pair s f a| ≤ pair s (fun v => |f v|) a := by
  refine (abs_integral_le_integral_abs ha.2).trans ?_
  apply integral_mono_on ha.2 ((inner_cont s hf).abs.intervalIntegrable _ _)
    ((inner_cont s hf.abs).intervalIntegrable _ _)
  intro u hu
  change |inner s f u| ≤ inner s (fun v => |f v|) u
  unfold inner
  apply (abs_integral_le_integral_abs hu.2).trans
  exact le_of_eq (integral_congr (fun v _ => by
    rw [abs_mul,abs_of_pos (show 0 < K s u v from exp_pos _)]))

def iteratePair (s t : ℝ) (f : Fn) : ℕ → Fn
  | 0 => f
  | n+1 => fun a => t * pair s (iteratePair s t f n) a

lemma iter_cont {s t : ℝ} {f : Fn} (hf : Continuous f) (n : ℕ) :
    Continuous (iteratePair s t f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact continuous_const.mul (tail_cont (inner_cont s ih))

lemma iter_split {s t : ℝ} {f : Fn} (hf : Continuous f)
    (eqn : ∀ a ∈ Icc (0:ℝ) 1, f a = tail s 0 a + t * pair s f a)
    (n : ℕ) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    iteratePair s t f n a = t^n * tail s n a + 1 * iteratePair s t f (n+1) a := by
  induction n generalizing a with
  | zero => simpa only [iteratePair,pow_zero,one_mul] using eqn a ha
  | succ n ih =>
    change t * pair s (iteratePair s t f n) a =
      t^(n+1) * pair s (tail s n) a + 1 * (t * pair s (iteratePair s t f (n+1)) a)
    rw [pair_blend ha (tail_continuous s n) (iter_cont hf (n+1)) ih,pow_succ]
    ring

lemma iter_bound {x t B : ℝ} (hx : 0 ≤ x)
    (ht : |t| * (budget x / exp (6*x)) ≤ 1/2)
    {f : Fn} (hf : Continuous f) (hb : 0 ≤ B) (bound : ∀ a ∈ Icc (0:ℝ) 1, ‖f a‖ ≤ B)
    (n : ℕ) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    ‖iteratePair (exp (6*x)) t f n a‖ ≤ B * (1/2:ℝ)^n := by
  induction n generalizing a with
  | zero => simpa only [iteratePair,pow_zero,mul_one] using bound a ha
  | succ n ih =>
    have hc := iter_cont (s := exp (6*x)) (t := t) hf n
    have le := (pair_abs (s := exp (6*x)) ha hc).trans
      (pair_bound hx ha (by positivity : 0 ≤ B * (1/2:ℝ)^n) hc.abs
        (fun v hv => ⟨abs_nonneg _,by simpa only [Real.norm_eq_abs] using ih v hv⟩)).2
    rw [iteratePair,Real.norm_eq_abs,abs_mul,pow_succ,← mul_assoc]
    apply (mul_le_mul_of_nonneg_left le (abs_nonneg t)).trans
    convert mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ B * (1/2:ℝ)^n) using 1
    ring

end P2143.Laplace
