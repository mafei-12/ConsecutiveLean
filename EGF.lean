import Rank
import Cancel

noncomputable section
open Finset PowerSeries
open scoped Classical
namespace Pattern

def A (n : ℕ) (p : Perm n) : ℂ := if Clear (word p) n then 1 else 0
def B (n : ℕ) (p : Perm n) : ℂ := if Tile (word p) n then (-1:ℂ)^n else 0
def term (n i : ℕ) (p : Perm n) : ℂ := if Split (word p) n i then (-1:ℂ)^(n-i) else 0

lemma factor (a b : ℕ) :
    mean (a+b) (term (a+b) a) = mean a (A a) * mean b (B b) := by
  let F := term (a+b) a
  have hs (s : Perm (a+b)) :
      mean a (fun p => mean b (fun q => F (s * block p q))) = mean a (A a) * mean b (B b) := by
    obtain ⟨l,r,h⟩ := arrange s
    have hh (p : Perm a) (q : Perm b) : F (s * block p q) = A a (l*p) * B b (r*q) := by
      simp only [F, term, Split, A, B, Nat.add_sub_cancel_left, (h p q).1.clear, (h p q).2.tile]
      split_ifs <;> simp_all only [zero_mul, one_mul, and_self, not_true_eq_false, false_and,
        and_false, not_false_eq_true]
    simp_rw [hh]
    rw [mean_prod (fun p => A a (l*p)) (fun q => B b (r*q)),mean_left,mean_left]
  calc
    _ = mean a (fun p => mean b (fun q => mean (a+b) (fun s => F (s * block p q)))) := by
        simp_rw [mean_right,mean_const]
        rfl
    _ = mean a (fun p => mean (a+b) (fun s => mean b (fun q => F (s * block p q)))) := by
        exact congrArg (mean a) (funext fun p => mean_comm (fun q s => F (s * block p q)))
    _ = _ := by
        rw [mean_comm (fun p s => mean b (fun q => F (s * block p q)))]
        simp_rw [hs, mean_const]

lemma factor_cut {n i : ℕ} (hi : i ≤ n) :
    mean n (term n i) = mean i (A i) * mean (n-i) (B (n-i)) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  exact factor i b

def avoidCount (n : ℕ) : ℕ := #{p : Perm n | Clear (word p) n}

def avoidance : PowerSeries ℂ := mk fun n => (avoidCount n : ℂ) / (n.factorial : ℂ)
def signedTiles : PowerSeries ℂ := mk fun n => mean n (B n)

lemma avoid_eq (n : ℕ) : coeff n avoidance = mean n (A n) := by
  simp only [avoidance, coeff_mk, mean, A, sum_boole, avoidCount]

lemma zeroA : coeff 0 avoidance = 1 := by
  have : A 0 = fun _ => 1 := by
    funext p
    exact if_pos (fun i hi => by omega)
  rw [avoid_eq,this,mean_const]

lemma zeroB : coeff 0 signedTiles = 1 := by
  have : B 0 = fun _ => 1 := by
    funext p
    simp [B,Tile]
  rw [signedTiles,coeff_mk,this,mean_const]

theorem product_eq : avoidance * signedTiles = 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i avoidance * coeff j signedTiles), coeff_one]
  by_cases hn : n = 0
  · subst n; simp [zeroA,zeroB]
  rw [if_neg hn]
  calc
    _ = ∑ i ∈ range (n+1), mean n (term n i) := by
      apply sum_congr rfl
      intro i hi
      rw [factor_cut (Nat.le_of_lt_succ (mem_range.mp hi)), avoid_eq, signedTiles,coeff_mk]
    _ = 0 := by
      simp only [mean,div_eq_mul_inv,← Finset.sum_mul]
      rw [sum_comm]
      have h (p : Perm n) : ∑ i ∈ range (n+1), term n i p = 0 :=
        cancel (word p) n (Nat.pos_of_ne_zero hn)
      simp_rw [h, sum_const_zero, zero_mul]

theorem reciprocal : avoidance⁻¹ = signedTiles := by
  have h : constantCoeff avoidance ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,zeroA]; exact one_ne_zero
  exact (PowerSeries.inv_eq_iff_mul_eq_one h).mpr (by rw [mul_comm, product_eq])

def tileCount (n : ℕ) : ℕ := #{p : Perm n | Tile (word p) n}

theorem reciprocal_coeff (n : ℕ) :
    coeff n avoidance⁻¹ = (tileCount n : ℂ) * (-1:ℂ)^n / (n.factorial : ℂ) := by
  rw [reciprocal, signedTiles, coeff_mk, mean]
  simp [B, ← sum_filter, tileCount]
end Pattern
