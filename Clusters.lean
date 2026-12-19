import Weighted

noncomputable section
open Finset PowerSeries
open scoped Classical
namespace P2143
open Pattern

abbrev Statistic := Word → ℕ → ℂ
def invariant (F : Statistic) := ∀ {w v n}, Same n w v → F w n = F v n
def avg (F : Statistic) (n : ℕ) : ℂ := mean n fun p => F (word p) n
def joint (F G : Statistic) (n i : ℕ) :=
  mean n fun s => F (word s) i * G (drop (word s) i) (n-i)

lemma independence {F G : Statistic} (hF : invariant F) (hG : invariant G) (a b : ℕ) :
    joint F G (a+b) a = avg F a * avg G b := by
  let J : Perm (a+b) → ℂ := fun s => F (word s) a * G (drop (word s) a) (a+b-a)
  let L : Perm a → ℂ := fun p => F (word p) a
  let M : Perm b → ℂ := fun q => G (word q) b
  have hs (s : Perm (a+b)) :
      mean a (fun p => mean b (fun q => J (s * block p q))) = avg F a * avg G b := by
    obtain ⟨l,r,h⟩ := arrange s
    have hh (p : Perm a) (q : Perm b) : J (s * block p q) = L (l*p) * M (r*q) := by
      unfold J
      rw [Nat.add_sub_cancel_left,hF (h p q).1,hG (h p q).2]
    simp_rw [hh]
    rw [mean_prod (fun p => L (l*p)) (fun q => M (r*q)),mean_left,mean_left]
    rfl
  calc
    _ = mean a (fun p => mean b (fun q => mean (a+b) (fun s => J (s * block p q)))) := by
      simp_rw [mean_right,mean_const]; rfl
    _ = mean a (fun p => mean (a+b) (fun s => mean b (fun q => J (s * block p q)))) := by
      exact congrArg (mean a) (funext fun p => mean_comm (fun q s => J (s * block p q)))
    _ = _ := by
      rw [mean_comm (fun p s => mean b (fun q => J (s * block p q)))]
      simp_rw [hs,mean_const]

variable (t : ℂ)
def series (t : ℂ) : PowerSeries ℂ := mk (avg (W t))
def clusters (t : ℂ) : PowerSeries ℂ := mk (avg (R t))

lemma W_inv : invariant (W t) := fun h => sameW t h
lemma R_inv : invariant (R t) := fun h => sameR t h

lemma prefix_avg (n : ℕ) : mean (n+1) (fun p => W t (word p) n) = avg (W t) n := by
  have h := independence (W_inv t) (G := fun _ _ => 1) (fun _ => rfl) n 1
  simpa only [joint,avg,mul_one,mean_const] using h

lemma coeff_product (n : ℕ) : coeff n (series t * clusters t) =
    mean n (fun p => conv t (word p) n) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (series t) * coeff j (clusters t))]
  calc
    _ = ∑ i ∈ range (n+1), joint (W t) (R t) n i := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [series,clusters,coeff_mk,coeff_mk,Nat.add_sub_cancel_left]
      exact (independence (W_inv t) (R_inv t) i b).symm
    _ = _ := by
      simp only [conv,joint,mean,div_eq_mul_inv,← Finset.sum_mul]
      rw [sum_comm]

lemma constW : coeff 0 (series t) = 1 := by
  simp only [series,coeff_mk,avg,W,mean_const]

lemma constR : coeff 0 (clusters t) = 0 := by
  simp only [clusters,coeff_mk,avg,R,mean_const]

theorem product : series t * (1-X-clusters t) = 1 := by
  rw [mul_sub,mul_sub,mul_one]
  ext n
  rw [map_sub,map_sub,coeff_one]
  cases n with
  | zero =>
    rw [coeff_zero_mul_X,coeff_mul]
    simp [constW,constR]
  | succ n =>
    rw [coeff_succ_mul_X,coeff_product, if_neg (Nat.succ_ne_zero _)]
    simp_rw [renewal]
    rw [series, coeff_mk, coeff_mk, ← prefix_avg t n]
    unfold avg mean
    rw [sum_sub_distrib]
    ring

theorem inverse : (series t)⁻¹ = 1-X-clusters t := by
  have h : constantCoeff (series t) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,constW]; exact one_ne_zero
  exact (PowerSeries.inv_eq_iff_mul_eq_one h).mpr (by rw [mul_comm,product])

def hits (w : Word) (n : ℕ) := #{m ∈ range n | Ends w (m+1)}
lemma weight (u : ℂ) (w : Word) (n : ℕ) : W (u-1) w n = u ^ hits w n := by
  induction n with
  | zero => simp [W,hits]
  | succ n ih =>
    rw [W,ih]
    unfold hits
    by_cases h : Ends w (n+1)
    · simp [act,h,range_add_one,filter_insert,pow_succ]
    · simp [act,h,range_add_one,filter_insert]

def occurrenceEGF (u : ℂ) : PowerSeries ℂ :=
  mk fun n => (∑ p : Perm n, u ^ hits (word p) n) / (n.factorial : ℂ)

theorem weighted_inverse (u : ℂ) : (occurrenceEGF u)⁻¹ = 1-X-clusters (u-1) := by
  have he : occurrenceEGF u = series (u-1) := by
    ext n
    simp only [occurrenceEGF, series, coeff_mk, avg, mean, weight]
  rw [he,inverse]

end P2143
