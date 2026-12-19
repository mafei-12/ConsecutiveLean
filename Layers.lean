import Pairs

/-! The integrals D_k in (2), in nested order. The right endpoint
weight uses phase (1-b) = 1/6 - phase b. -/
noncomputable section
open Real Set intervalIntegral Filter LogScale Polynomial
open scoped Topology
namespace P2143.Laplace

def tail (s : ℝ) : ℕ → Fn
  | 0 => fun a => ∫ b in a..1, weight s (1-b)
  | k+1 => pair s (tail s k)

def D (s : ℝ) (k : ℕ) := ∫ a in (0:ℝ)..1, weight s a * tail s k a
def L (k : ℕ) (x : ℝ) := exp (6*x) ^ (k+2) * D (exp (6*x)) k

lemma reflected (x : ℝ) : phase (1-x) = 1/6 - phase x := by unfold phase; ring

lemma tail_continuous (s : ℝ) (k : ℕ) : Continuous (tail s k) := by
  induction k with
  | zero => exact tail_cont (show Continuous (fun b => weight s (1-b)) by fun_prop)
  | succ k ih => exact tail_cont (inner_cont s ih)

lemma tail_bound (k : ℕ) {x a : ℝ} (hx : 0 ≤ x) (ha : a ∈ Icc (0:ℝ) 1) :
    tail (exp (6*x)) k a ∈ Icc 0 (3 / exp (6*x) * (budget x / exp (6*x)) ^ k) := by
  induction k generalizing a with
  | zero =>
    simp only [tail,pow_zero,mul_one,integral_comp_sub_left (weight (exp (6*x))) 1,sub_self]
    have hr : 1-a ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
    have hw : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ weight (exp (6*x)) u :=
      fun u hu => mul_nonneg hu.1 (exp_pos _).le
    refine ⟨intervalIntegral.integral_nonneg hr.1
      (fun u hu => hw _ ⟨hu.1,hu.2.trans hr.2⟩),?_⟩
    apply le_trans _ (endpoint (exp_pos _))
    have c := weight_cont (exp (6*x))
    rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 (1-a))
      (c.intervalIntegrable (1-a) 1)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hr.2
      fun u hu => hw _ ⟨hr.1.trans hu.1,hu.2⟩)
  | succ k ih =>
    rw [tail,pow_succ,← mul_assoc]
    exact pair_bound hx ha (by unfold budget; positivity) (tail_continuous _ _) (fun _ e => ih e)

lemma D_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    D (exp (6*x)) k ∈ Icc 0 (3 / exp (6*x) * (budget x / exp (6*x)) ^ k *
      (3 / exp (6*x))) := by
  let s := exp (6*x)
  let B := 3 / s * (budget x / s) ^ k
  have hB : 0 ≤ B := by unfold B s budget; positivity
  have hw : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ weight s u :=
    fun u hu => mul_nonneg hu.1 (exp_pos _).le
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun u hu =>
    mul_nonneg (hw u hu) (tail_bound k hx hu).1,?_⟩
  calc
    D s k ≤ ∫ a in (0:ℝ)..1, B * weight s a := by
      apply integral_mono_on zero_le_one
        (((weight_cont s).mul (tail_continuous s k)).intervalIntegrable _ _)
        ((continuous_const.mul (weight_cont s)).intervalIntegrable _ _)
      intro u hu
      change weight s u * tail s k u ≤ B * weight s u
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (tail_bound k hx hu).2 (hw u hu)
    _ ≤ B * (3/s) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (endpoint (exp_pos _)) hB

/-- Uniform in k. No asymptotic expansion is used for this estimate. -/
theorem layer_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖L k x‖ ≤ 9 * budget x ^ k := by
  obtain ⟨a,b⟩ := D_bound k hx
  rw [L, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) a)]
  refine (mul_le_mul_of_nonneg_left b (pow_nonneg (exp_pos _).le (k+2))).trans ?_
  rw [pow_add,div_pow]
  field_simp
  exact le_of_eq (by ring)

lemma budget_small : ∀ᶠ x in atTop, budget x ≤ exp x := by
  let p : ℝ[X] := C (24*exp 1) * (1 + C 3 * X)
  filter_upwards [p.tendsto_div_exp_atTop.eventually_lt_const zero_lt_one] with x hx
  have h := (div_lt_one (exp_pos x)).mp hx
  simpa [budget,p] using h.le

theorem uniform_majorant :
    ∀ᶠ x in atTop, ∀ i, ‖layerTerm L i x‖ ≤ 9 / exp x ^ i := by
  filter_upwards [budget_small, eventually_ge_atTop 0] with x he hx i
  rw [layerTerm,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_div,
    norm_pow,Real.norm_eq_abs (exp x),abs_of_pos (exp_pos _)]
  have e := (layer_bound i hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold budget; positivity) he i)
      (by norm_num : (0:ℝ) ≤ 9))
  refine (div_le_div_of_nonneg_right e (by positivity : (0:ℝ) ≤ exp x ^ (2*i))).trans ?_
  rw [mul_comm 2 i,pow_mul]; field_simp; exact le_rfl

/-- The two analytic tasks left are the identity with the combinatorial
function and the fixed-k estimates. The infinite summation is unconditional. -/
theorem reduction (V : ℕ → Row)
    (identity : ∀ᶠ x in atTop, HasSum (fun k => layerTerm L k x) (normalized x))
    (fixed : ∀ k, Expansion (L k) (V k))
    (degree : ∀ k j m, k < m → (V k j).coeff m = 0)
    (leading : ∀ k, (V k 0).coeff k ≠ 0) :
    ¬ DFiniteAtZero (omegaFun 0) :=
  not_dfinite_of_expansion
    (merge_expansion _ _ _ fixed identity ⟨9,by norm_num,uniform_majorant⟩)
    (merged_staircase V degree leading)

end P2143.Laplace
