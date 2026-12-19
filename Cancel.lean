import Local

noncomputable section
open Finset
open scoped Classical
namespace Pattern

lemma Chain.peel {w n} (h : Chain w n) (hn : 6 < n) :
    ∃ d, (d = 3 ∨ d = 5) ∧ Chain (drop w d) (n-d) := by
  cases h with
  | last => omega
  | step a b c => exact ⟨_, b, by simpa using c⟩

lemma cancel (w : Word) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ range (n+1), if Split w n i then (-1:ℂ)^(n-i) else 0) = 0 := by
  by_cases ex : ∃ i, i+6 ≤ n ∧ Hit (drop w i)
  · let r := Nat.find ex
    have hr : r+6 ≤ n ∧ Hit (drop w r) := Nat.find_spec ex
    have first : ∀ i, i+6 ≤ n → Hit (drop w i) → r ≤ i :=
      fun i hi h => Nat.find_min' ex ⟨hi,h⟩
    have free : ∀ i ≤ n, Clear w i ↔ i < r+6 := by
      intro i hi
      constructor
      · exact fun h => lt_of_not_ge fun e => h r e hr.2
      · intro h j hj wh
        have := first j (by omega) wh
        omega
    by_cases he : r+6 = n
    · apply pair_zero (a := r) (b := n-1) (by omega) (by omega) (by omega)
      intro i hi
      rw [Split,free i hi]
      constructor
      · rintro ⟨h, e|e|c⟩
        · omega
        · omega
        · obtain ⟨a,b⟩ := c.info
          have := first i (by omega) a
          omega
      · rintro (rfl|rfl)
        · exact ⟨by omega, .inr (.inr (by rw [show n-r = 6 by omega]; exact .last hr.2))⟩
        · exact ⟨by omega, .inr (.inl (by omega))⟩
    have shape : ∀ i ≤ n, Split w n i → Chain (drop w i) (n-i) ∧
        (i = r ∨ i = r+3 ∨ i = r+5) := by
      intro i hi h
      have a := (free i hi).mp h.1
      have c : Chain (drop w i) (n-i) := by
        rcases h.2 with h|h|h
        · omega
        · omega
        · exact h
      have b := c.info
      have e := first i (by omega) b.1
      exact ⟨c, e.eq_or_lt.imp Eq.symm (fun lt => gap hr.2 b.1 lt a)⟩
    by_cases hc : Chain (drop w r) (n-r)
    · obtain ⟨d,hd,ht⟩ := hc.peel (by omega)
      rw [drop_drop, Nat.sub_sub] at ht
      apply pair_zero (a := r) (b := r+d) (by omega) (by omega) (by omega)
      intro i hi
      constructor
      · intro h
        obtain ⟨c,hc'⟩ := shape i hi h
        by_contra e
        have g := c.info.1
        have f := ht.info.1
        have : i < r+d ∨ r+d < i := by omega
        rcases this with l|l
        · have := gap g f l (by omega); omega
        · have := gap f g l (by omega); omega
      · intro e
        refine ⟨(free i hi).mpr (by omega), .inr (.inr ?_)⟩
        rcases e with h|h
        · rwa [h]
        · rwa [h]
    · apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      apply if_neg
      intro h
      obtain ⟨c,e⟩ := shape i (by omega) h
      apply hc
      rcases e with e|e|e
      · rwa [← e]
      · rw [e, ← drop_drop] at c
        rw [show n-r = 3+(n-(r+3)) by omega]
        exact .step hr.2 (.inl rfl) c
      · rw [e, ← drop_drop] at c
        rw [show n-r = 5+(n-(r+5)) by omega]
        exact .step hr.2 (.inr rfl) c
  · apply pair_zero (a := n-1) (b := n) (by omega) le_rfl (by omega)
    intro i hi
    have a : Clear w i := fun j hj e => ex ⟨j,by omega,e⟩
    rw [Split, and_iff_right a]
    constructor
    · rintro (e|e|c)
      · omega
      · omega
      · have := c.info
        exact False.elim (ex ⟨i,by omega,this.1⟩)
    · intro e
      unfold Tile
      omega
end Pattern
