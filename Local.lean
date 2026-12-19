import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Cancellation for the consecutive pattern 264153, before taking expectations. -/
noncomputable section
open Finset
open scoped Classical
namespace Pattern
abbrev Word := ℕ → ℕ

def drop (w : Word) (i : ℕ) : Word := fun j => w (i+j)

@[simp] lemma drop_zero (w : Word) : drop w 0 = w := by
  funext j; simp [drop]

@[simp] lemma drop_drop (w : Word) (i j : ℕ) : drop (drop w i) j = drop w (i+j) := by
  funext k; simp [drop, Nat.add_assoc]

def Hit (w : Word) : Prop :=
  w 3 < w 0 ∧ w 0 < w 5 ∧ w 5 < w 2 ∧ w 2 < w 4 ∧ w 4 < w 1

def Clear (w : Word) (n : ℕ) : Prop := ∀ i, i + 6 ≤ n → ¬Hit (drop w i)

inductive Chain : Word → ℕ → Prop
  | last {w} (h : Hit w) : Chain w 6
  | step {w d m} (h : Hit w) (hd : d = 3 ∨ d = 5)
      (tail : Chain (drop w d) m) : Chain w (d+m)

lemma Chain.info {w n} (h : Chain w n) : Hit w ∧ 6 ≤ n := by
  induction h with
  | last h => exact ⟨h, le_rfl⟩
  | step h _ _ ih => exact ⟨h, by omega⟩

def Same (n : ℕ) (w v : Word) : Prop :=
  ∀ i j, i < n → j < n → (w i < w j ↔ v i < v j)

lemma Same.symm {w v n} (h : Same n w v) : Same n v w :=
  fun i j a b => (h i j a b).symm

lemma Same.hit {w v n} (h : Same n w v) (hn : 6 ≤ n) : Hit w ↔ Hit v := by
  unfold Hit
  rw [h 3 0 (by omega) (by omega), h 0 5 (by omega) (by omega),
    h 5 2 (by omega) (by omega), h 2 4 (by omega) (by omega), h 4 1 (by omega) (by omega)]

lemma Same.seg {w v n i m} (h : Same n w v) (hi : i + m ≤ n) :
    Same m (drop w i) (drop v i) :=
  fun a b ha hb => h (i+a) (i+b) (by omega) (by omega)

lemma Same.clear {w v n} (h : Same n w v) : Clear w n ↔ Clear v n := by
  unfold Clear
  exact forall_congr' fun _ => forall_congr' fun hi => not_congr ((h.seg hi).hit le_rfl)

lemma Chain.transport {w v n} (hc : Chain w n) (h : Same n w v) : Chain v n := by
  induction hc generalizing v with
  | last a => exact .last ((h.hit le_rfl).mp a)
  | step a b c ih =>
    exact .step ((h.hit (by have := c.info; omega)).mp a) b (ih (h.seg le_rfl))

def Tile (w : Word) (n : ℕ) := n = 0 ∨ n = 1 ∨ Chain w n

lemma Same.tile {w v n} (h : Same n w v) : Tile w n ↔ Tile v n :=
  or_congr_right (or_congr_right
    ⟨fun a => a.transport h, fun a => a.transport h.symm⟩)

lemma gap {w : Word} {r i : ℕ} (hr : Hit (drop w r)) (hi : Hit (drop w i))
    (hlt : r < i) (hle : i < r+6) : i = r+3 ∨ i = r+5 := by
  have aux : i = r+1 ∨ i = r+2 ∨ i = r+3 ∨ i = r+4 ∨ i = r+5 := by omega
  rcases aux with e|e|e|e|e
  · subst i; simp only [Hit, drop, Nat.add_assoc, Nat.add_zero] at hr hi
    norm_num at hi; omega
  · subst i; simp only [Hit, drop, Nat.add_assoc, Nat.add_zero] at hr hi
    norm_num at hi; omega
  · exact .inl e
  · subst i; simp only [Hit, drop, Nat.add_assoc, Nat.add_zero] at hr hi
    norm_num at hi; omega
  · exact .inr e

def Split (w : Word) (n i : ℕ) := Clear w i ∧ Tile (drop w i) (n-i)

lemma pair_zero {n a b : ℕ} (hab : a < b) (hb : b ≤ n)
    (hd : b = a+1 ∨ b = a+3 ∨ b = a+5) (P : ℕ → Prop)
    (hp : ∀ i ≤ n, P i ↔ i = a ∨ i = b) :
    (∑ i ∈ range (n+1), if P i then (-1:ℂ)^(n-i) else 0) = 0 := by
  rw [← sum_subset (s₁ := ({a,b} : Finset ℕ)) (s₂ := range (n+1))
      (f := fun i => if P i then (-1:ℂ)^(n-i) else 0) (by intro i hi; simp at hi; rw [mem_range]; omega) (by
    intro i hi hnot
    rw [if_neg]
    simp only [mem_insert, mem_singleton] at hnot
    exact mt (hp i (by simpa using hi)).mp hnot)]
  rw [sum_insert (by simp [hab.ne]), sum_singleton, if_pos ((hp a (by omega)).mpr (.inl rfl)),
    if_pos ((hp b hb).mpr (.inr rfl)), show n-a = n-b + (b-a) by omega, pow_add]
  have : b-a = 1 ∨ b-a = 3 ∨ b-a = 5 := by omega
  rcases this with h|h|h <;> rw [h] <;> ring

end Pattern
