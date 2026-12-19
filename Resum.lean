import Reduction

/-! Summing layers of increasing exponential order. -/
noncomputable section
open Finset Polynomial Real Filter
open scoped Topology
namespace LogScale

lemma rem_compare {P Q : Row} (f g : Fn) (n : ℕ) (h : ∀ i ≤ n, P i = Q i) (x : ℝ) :
    remainder f P n x = remainder g Q n x + exp x ^ n * (f x - g x) := by
  induction n with
  | zero => simp only [remainder,h 0 le_rfl]; ring
  | succ n ih =>
    simp only [remainder, h (n+1) le_rfl, ih (fun i hi => h i (by omega))]
    ring

lemma geom_tail (f : ℕ → ℝ) (s C a : ℝ) (hs : HasSum f s) (ha : 2 ≤ a)
    (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C / a^k) (n : ℕ) :
    ‖a^n * (s - ∑ i ∈ range (n+1), f i)‖ ≤ (2*C)/a := by
  have ha' : 0 < a := by linarith
  have ea := (hs.summable.sum_add_tsum_nat_add (n+1)).trans hs.tsum_eq
  rw [← ea,add_sub_cancel_left,norm_mul,Real.norm_eq_abs (a^n),abs_of_pos (by positivity)]
  have bound (i : ℕ) : ‖f (i+(n+1))‖ ≤ C / a^(n+1) * (1/2:ℝ)^i := by
    apply (h _).trans
    rw [show C / a^(i+(n+1)) = C / a^(n+1) * (a⁻¹)^i by rw [pow_add]; ring, one_div]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ a⁻¹)
      (by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) ha) i) (by positivity : 0 ≤ C / a^(n+1))
  have hsum : HasSum (fun i => C / a^(n+1) * (1/2:ℝ)^i) (C / a^(n+1) * 2) := by
    convert! (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).mul_left (C / a^(n+1)) using 1
    ring
  have habs : Summable (fun i => ‖f (i+(n+1))‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) bound hsum.summable
  refine (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm habs).trans
    (hasSum_le bound habs.hasSum hsum)) (by positivity : 0 ≤ a^n)).trans ?_
  rw [pow_succ]; field_simp; exact le_rfl

def layerTerm (L : ℕ → Fn) (i : ℕ) (x : ℝ) := (-1:ℝ)^i * (L i x / exp x ^ (2*i))
def layerRow (V : ℕ → Row) (i n : ℕ) := C ((-1:ℝ)^i) * shift (V i) (2*i) n
def merged (V : ℕ → Row) : Row := fun n => ∑ i ∈ range (n+1), layerRow V i n

lemma merged_truncate (V : ℕ → Row) {m n : ℕ} (hm : m ≤ n) :
    merged V m = ∑ i ∈ range (n+1), layerRow V i m := by
  apply sum_subset (range_mono (by omega : m+1 ≤ n+1))
  intro i _ hi
  simp only [mem_range] at hi
  simp [layerRow,shift,show ¬ 2*i ≤ m by omega]

lemma merge_expansion (L : ℕ → Fn) (V : ℕ → Row) (f : Fn)
    (hex : ∀ i, Expansion (L i) (V i))
    (identity : ∀ᶠ x in atTop, HasSum (fun i => layerTerm L i x) (f x))
    (majorant : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x in atTop, ∀ i, ‖layerTerm L i x‖ ≤ A / exp x ^ i) :
    Expansion f (merged V) := by
  obtain ⟨A,hA,b⟩ := majorant
  intro n
  let g := fun x => ∑ i ∈ range (n+1), layerTerm L i x
  have h : Expansion g (fun m => ∑ i ∈ range (n+1), layerRow V i m) :=
    expand_sum _ (layerTerm L) (layerRow V) (fun i => ((hex i).divide (2*i)).const_mul _)
  have ht : Tendsto (fun x => exp x ^ n * (f x - g x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (tendsto_exp_atTop.const_div_atTop (2*A))
    filter_upwards [identity,b,tendsto_exp_atTop.eventually (eventually_ge_atTop 2)] with x hx hb he
    exact geom_tail (fun i => layerTerm L i x) _ _ _ hx he hA hb n
  have a := (h n).add ht
  rw [zero_add] at a
  exact a.congr fun x => (rem_compare f g n (fun _ hm => merged_truncate V hm) x).symm

lemma merged_staircase (V : ℕ → Row)
    (hb : ∀ i j k, i < k → (V i j).coeff k = 0)
    (ht : ∀ i, (V i 0).coeff i ≠ 0) : Staircase (merged V) := by
  constructor
  · intro n k h
    unfold merged
    rw [finsetSum_coeff]
    apply sum_eq_zero
    intro i _
    rw [layerRow,coeff_C_mul,shift]
    split
    · rw [hb _ _ _ (by omega),mul_zero]
    · simp
  · intro k
    unfold merged
    rw [finsetSum_coeff, sum_eq_single_of_mem k (mem_range.mpr (by omega)) (by
      intro i _ hne
      rw [layerRow,coeff_C_mul,shift]
      split
      · rw [hb _ _ _ (by omega),mul_zero]
      · simp)]
    rw [layerRow,coeff_C_mul,shift,if_pos le_rfl,Nat.sub_self]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ht k)

end LogScale
