import Gauge

/-! D-finiteness here is local at 0. Both the independent variable and
the polynomial coefficients are complex. No global ODE is assumed. -/
noncomputable section
open Finset Polynomial Filter Real
open scoped Topology ComplexConjugate
namespace LogScale

def operatorVal (y : ℂ → ℂ) (d : ℕ) (p : ℕ → ℂ[X]) (z : ℂ) :=
  ∑ i ∈ range (d+1), (p i).eval z * iteratedDeriv i y z

def DFiniteAtZero (y : ℂ → ℂ) : Prop :=
  ∃ (d : ℕ) (p : ℕ → ℂ[X]), p d ≠ 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), operatorVal y d p z = 0

variable {y : ℂ → ℂ}

lemma global_ode (dy : Differentiable ℂ y) {d : ℕ} {p : ℕ → ℂ[X]}
    (h : ∀ᶠ z in 𝓝 (0:ℂ), operatorVal y d p z = 0) (z : ℂ) : operatorVal y d p z = 0 := by
  have he : Differentiable ℂ (operatorVal y d p) :=
    Differentiable.fun_sum fun i _ => (p i).differentiable.mul (all_diff dy i)
  have a : AnalyticOnNhd ℂ (operatorVal y d p) Set.univ := fun x _ => he.analyticAt x
  have b : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) Set.univ := fun _ _ => analyticAt_const
  exact a.eqOn_of_preconnected_of_eventuallyEq b isPreconnected_univ
    (Set.mem_univ (0:ℂ)) h (Set.mem_univ z)

def RealAxis (y : ℂ → ℂ) := ∀ x : ℝ, ((y x).re : ℂ) = y x

lemma real_jet_eq (dy : Differentiable ℂ y) (hy : RealAxis y) (n : ℕ) (x : ℝ) :
    (realJet y n x : ℂ) = iteratedDeriv n y (x : ℂ) := by
  induction n generalizing x with
  | zero => simpa [realJet] using hy x
  | succ n ih =>
    have a := (chain_realJet dy n x).ofReal_comp
    rw [funext ih] at a
    rw [iteratedDeriv_succ]
    exact a.unique ((all_diff dy n (x:ℂ)).hasDerivAt.comp_ofReal)

def projection (q : ℂ[X]) (c : ℂ) : ℝ[X] :=
  ∑ i ∈ range (q.natDegree+1), C (c*q.coeff i).re * (-(X : ℝ[X])^2)^i

lemma projection_eval (q : ℂ[X]) (c : ℂ) (x : ℝ) :
    (projection q c).eval x = (c * q.eval (↑(-(x^2) : ℝ))).re := by
  rw [eval_eq_sum_range (p := q),Finset.mul_sum,Complex.re_sum,projection,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← Complex.ofReal_pow,Complex.mul_re (c * q.coeff i),Complex.ofReal_re,Complex.ofReal_im]
  simp

lemma projection_faithful (q : ℂ[X]) (h : ∀ c, projection q c = 0) : q = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  let z : ℕ → ℂ := fun k => ↑(-((k:ℝ)^2))
  have inj : Function.Injective z := by
    intro i j e
    have e' : (i:ℝ)^2 = (j:ℝ)^2 := neg_injective (Complex.ofReal_injective e)
    have ei : (i:ℝ) = (j:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
    exact_mod_cast ei
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨k,rfl⟩
  simp only [Set.mem_ofPred_eq,eval_zero]
  let c := conj (q.eval (z k))
  have a := projection_eval q c k
  change (projection q c).eval (k:ℝ) = (c * q.eval (z k)).re at a
  unfold c at a
  rw [h _,eval_zero,mul_comm,Complex.mul_conj,Complex.ofReal_re] at a
  exact Complex.normSq_eq_zero.mp a.symm

def substPoly (p : ℕ → ℂ[X]) (c : ℂ) (d i : ℕ) : ℝ[X] :=
  projection (p i) c * (C (-2) * (X : ℝ[X])^2)^(d-i)

lemma scaled_relation (dy : Differentiable ℂ y) (hy : RealAxis y) (d : ℕ) (p : ℕ → ℂ[X])
    (eq : ∀ z, operatorVal y d p z = 0) (c : ℂ) (x : ℝ) :
    ∑ i ∈ range (d+1), (substPoly p c d i).eval (exp x) * scaled (realJet y) i x = 0 := by
  have e := congrArg (fun a : ℂ => (c*a).re) (eq (point x))
  simp only [operatorVal,Finset.mul_sum,Complex.re_sum,mul_zero,Complex.zero_re] at e
  calc
    _ = (∑ i ∈ range (d+1), (c * ((p i).eval (↑(point x) : ℂ) * iteratedDeriv i y (point x))).re)
        * (speed x ^ d * factor x) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have hle := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [substPoly,eval_mul,projection_eval,eval_pow,eval_mul,eval_C,eval_pow,eval_X,scaled,
        ← real_jet_eq dy hy,← mul_assoc c,Complex.mul_re (c * _),Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero]
      have a : speed x ^ (d-i) * speed x ^ i = speed x ^ d := by
        rw [← pow_add,Nat.sub_add_cancel hle]
      rw [← a]
      unfold speed point; ring
    _ = 0 := by rw [e,zero_mul]

theorem not_dfinite (dy : Differentiable ℂ y) (hy : RealAxis y)
    {P : Row} (h : Expansion (scaled (realJet y) 0) P) (hp : Staircase P) :
    ¬ DFiniteAtZero y := by
  rintro ⟨d,p,hd,e⟩
  apply hd
  apply projection_faithful
  intro c
  have a := scaled_independent dy h hp d (substPoly p c d)
    (scaled_relation dy hy d p (global_ode dy e) c) d le_rfl
  simpa [substPoly] using a

end LogScale
