import Rank

/-! Weighted consecutive 2143, local renewal equation. -/
noncomputable section
open Finset
open scoped Classical
namespace P2143
open Pattern

def Hit (w : Word) := w 1 < w 0 ∧ w 0 < w 3 ∧ w 3 < w 2
def Ends (w : Word) (n : ℕ) := 4 ≤ n ∧ Hit (drop w (n-4))
def act (t : ℂ) (w : Word) (n : ℕ) := if Ends w n then t else 0

def W (t : ℂ) (w : Word) : ℕ → ℂ
  | 0 => 1
  | n+1 => W t w n * (1 + act t w (n+1))

def R (t : ℂ) (w : Word) : ℕ → ℂ
  | 0 | 1 | 2 | 3 => 0
  | n+4 => act t w (n+4) * ((if n = 0 then 1 else 0) + R t w (n+2) + R t w (n+1))

variable (t : ℂ) (w : Word)

lemma ends4 (n) : Ends w (n+4) ↔ Hit (drop w n) := by simp [Ends]

lemma disjoint (n : ℕ) (h : Ends w (n+4)) : ¬Ends w (n+3) := by
  cases n with
  | zero => simp [Ends]
  | succ n =>
    change ¬Ends w (n+4)
    rw [ends4] at h ⊢
    simp only [Hit,drop,Nat.add_zero,Nat.add_assoc] at h ⊢
    norm_num at h
    omega

lemma sameAct {w v : Word} {n} (h : Same n w v) : act t w n = act t v n := by
  by_cases hn : 4 ≤ n
  · have e := h.seg (show n-4+4 ≤ n by omega)
    have eq : Hit (drop w (n-4)) ↔ Hit (drop v (n-4)) := by
      unfold Hit
      rw [e 1 0 (by decide) (by decide),e 0 3 (by decide) (by decide),
        e 3 2 (by decide) (by decide)]
    have he : Ends w n ↔ Ends v n := and_congr_right fun _ => eq
    unfold act
    by_cases ha : Ends w n
    · rw [if_pos ha,if_pos (he.mp ha)]
    · rw [if_neg ha,if_neg (mt he.mpr ha)]
  · simp [act,Ends,hn]

lemma sameW {w v : Word} {n} (h : Same n w v) : W t w n = W t v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : Same n w v := fun i j hi hj => h i j (by omega) (by omega)
    rw [W,W,ih a,sameAct t h]

lemma sameR {w v : Word} {n} (h : Same n w v) : R t w n = R t v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | n+4 =>
      have sub : ∀ m < n+4, Same m w v := fun m hm i j a b => h i j (by omega) (by omega)
      rw [R,R,sameAct t h,ih (n+2) (by omega) (sub _ (by omega)),
        ih (n+1) (by omega) (sub _ (by omega))]

def conv (t : ℂ) (w : Word) (n : ℕ) :=
  ∑ i ∈ range (n+1), W t w i * R t (drop w i) (n-i)

lemma extend (m N : ℕ) (hm : m < N) :
    (∑ i ∈ range N, W t w i * R t (drop w i) (m-i)) = conv t w m := by
  symm
  apply sum_subset (range_mono hm)
  intro i _ hi
  rw [mem_range] at hi
  rw [show m-i = 0 by omega, R,mul_zero]

lemma r_short {m : ℕ} (h : m < 4) : R t w m = 0 := by
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> rfl

lemma last_rule (n i : ℕ) :
    R t (drop w i) (n+4-i) = act t w (n+4) *
      ((if i=n then 1 else 0) + R t (drop w i) (n+2-i) + R t (drop w i) (n+1-i)) := by
  by_cases hi : i ≤ n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    have e : act t (drop w i) (j+4) = act t w (i+j+4) := by
      simp [act,ends4,drop_drop]
    rw [show i+j+4-i = j+4 by omega, R,e, show i+j+2-i = j+2 by omega,
      show i+j+1-i = j+1 by omega]
    simp
  · rw [r_short t _ (by omega),if_neg (by omega),r_short t _ (by omega),r_short t _ (by omega)]
    ring

lemma conv_rule (n : ℕ) : conv t w (n+4) =
    act t w (n+4) * (W t w n + conv t w (n+2) + conv t w (n+1)) := by
  unfold conv
  simp_rw [last_rule]
  simp_rw [show ∀ a b c d e : ℂ, a * (b * (c+d+e)) = b * (a*c+a*d+a*e) from
    fun a b c d e => by ring]
  rw [← mul_sum,sum_add_distrib,sum_add_distrib, extend t w (n+2) _ (by omega),
      extend t w (n+1) _ (by omega)]
  simp [conv,show n < n+4+1 by omega]

theorem renewal (n : ℕ) : conv t w (n+1) = W t w (n+1) - W t w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => norm_num [conv,sum_range_succ,W,R,act,Ends]
    | m+3 =>
      change conv t w (m+4) = W t w (m+4) - W t w (m+3)
      rw [conv_rule,ih (m+1) (by omega),ih m (by omega),
        show W t w (m+4) = W t w (m+3) * (1 + act t w (m+4)) from rfl]
      by_cases e : Ends w (m+4)
      · have a : W t w (m+3) = W t w (m+2) := by
          rw [W,act,if_neg (disjoint w m e)]; ring
        rw [a]; ring
      · rw [act,if_neg e]; ring

end P2143
