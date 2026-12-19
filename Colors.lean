import EGF

/-! The eight-level witness. Sorting by (level, value) and retaining the level
of each value is an injective encoding; no probability axioms are needed. -/
noncomputable section
open Finset
open scoped Classical
namespace Pattern

def level (i : ℕ) : Fin 8 :=
  match i % 8 with
  | 0 => 2
  | 1 => 7
  | 2 => 4
  | 3 => 1
  | 4 => 6
  | 5 => 3
  | 6 => 0
  | _ => 5

lemma level_shift (i : ℕ) : level (8+i) = level i := by
  unfold level
  rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]

def Ordered (w : Word) (n : ℕ) :=
  ∀ i j, i < n → j < n → level i < level j → w i < w j

lemma first_two {w n} (h : Ordered w n) (hn : 9 ≤ n) :
    Hit w ∧ Hit (drop w 3) := by
  simp only [Hit,drop]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩ <;>
    apply h <;> first | decide | omega

lemma periodic {w : Word} (k : ℕ) (h : Ordered w (8*k+9)) : Chain w (8*k+9) := by
  induction k generalizing w with
  | zero =>
    obtain ⟨a,b⟩ := first_two h (by omega)
    exact .step (d := 3) (m := 6) a (.inl rfl) (.last b)
  | succ k ih =>
    obtain ⟨a,b⟩ := first_two h (by omega)
    have tail : Ordered (drop w 8) (8*k+9) := by
      intro i j hi hj hij
      exact h (8+i) (8+j) (by omega) (by omega) (by simpa [level_shift] using hij)
    rw [show 8*(k+1)+9 = 3+(5+(8*k+9)) by omega]
    apply Chain.step (d := 3) (m := 5+(8*k+9)) a (.inl rfl)
    apply Chain.step (d := 5) (m := 8*k+9) b (.inr rfl)
    rw [drop_drop]
    exact ih tail

variable {n : ℕ}
def relabel (c : Fin n → Fin 8) : Perm n :=
  rank (fun i => toLex (c i,i)) (by
    intro i j e
    exact congrArg Prod.snd (toLex.injective e))

lemma relabel_lt (c : Fin n → Fin 8) (i j : Fin n) (h : c i < c j) :
    relabel c i < relabel c j := by
  unfold relabel
  exact (rank_lt (fun x => toLex (c x,x)) (by
    intro x y e; exact congrArg Prod.snd (toLex.injective e)) i j).mpr
      (Prod.Lex.lt_iff.mpr (.inl h))

def colors (p : Perm n) : Fin n → Fin 8 := fun j => level (p.symm j).val
def sortedPerm (p : Perm n) : Perm n := relabel (colors p) * p

lemma ordered_sort (p : Perm n) : Ordered (word (sortedPerm p)) n := by
  intro i j hi hj hij
  rw [word_at _ hi,word_at _ hj]
  change relabel (colors p) (p ⟨i,hi⟩) < relabel (colors p) (p ⟨j,hj⟩)
  apply relabel_lt
  simpa [colors] using hij

lemma encode_bound (h : ∀ p : Perm n, Tile (word (sortedPerm p)) n) :
    n.factorial ≤ tileCount n * 8^n := by
  let S := {p : Perm n // Tile (word p) n}
  let encode : Perm n → S × (Fin n → Fin 8) :=
    fun p => (⟨sortedPerm p,h p⟩,colors p)
  have inj : Function.Injective encode := by
    intro p q e
    have a : sortedPerm p = sortedPerm q := congrArg (fun x => x.1.val) e
    have b : colors p = colors q := congrArg Prod.snd e
    unfold sortedPerm at a
    rw [b] at a
    exact mul_left_cancel a
  have bound := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin,
      Fintype.card_fin] at bound
  have hs : Fintype.card S = tileCount n := Fintype.card_subtype _
  rwa [hs] at bound

theorem count_bound (k : ℕ) :
    (8*k+9).factorial ≤ tileCount (8*k+9) * 8^(8*k+9) :=
  encode_bound fun p => .inr (.inr (periodic k (ordered_sort p)))

end Pattern
