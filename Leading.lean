import Band

noncomputable section
open Real Filter LogScale Polynomial
open scoped Topology
namespace P2143.Laplace

/-- The top log coefficient cannot vanish. No value for the coefficient is assumed. -/
lemma nonzero_top {k : ℕ} {p : ℝ[X]}
    (h : Tendsto (fun x => L k x - p.eval x) atTop (𝓝 0))
    (hd : ∀ m > k, p.coeff m = 0) : p.coeff k ≠ 0 := by
  intro bad
  have hlt : p.degree < (X^k : ℝ[X]).degree := by
    rw [degree_X_pow,degree_lt_iff_coeff_zero]
    intro m hm
    rcases hm.eq_or_lt with a|a
    · rwa [← a]
    · exact hd m a
  have small := p.div_tendsto_atTop_zero_of_degree_lt (X^k) hlt
  obtain ⟨c,hc,low⟩ := layer_lower k
  have hpos : 0 < c/2 := by positivity
  obtain ⟨x,⟨⟨a,b⟩,d⟩,e⟩ := (((low.and (h.eventually_lt_const hpos)).and
    (small.eventually_lt_const hpos)).and (eventually_ge_atTop 1)).exists
  simp only [eval_pow,eval_X] at d
  have u := one_le_pow₀ (n := k) e
  have t := (div_lt_iff₀ (by linarith : 0 < x^k)).mp d
  nlinarith

theorem reduction_value_only (V : ℕ → Row)
    (identity : ∀ᶠ x in atTop, HasSum (fun k => layerTerm L k x) (normalized x))
    (fixed : ∀ k, Expansion (L k) (V k))
    (degree : ∀ k j m, k < m → (V k j).coeff m = 0) :
    ¬ DFiniteAtZero (omegaFun 0) :=
  reduction V identity fixed degree (fun k =>
    nonzero_top (p := V k 0) (fixed k 0) (degree k 0))

end P2143.Laplace
