import Local

/-! Relabelling positions in two disjoint intervals of a uniform permutation. -/
noncomputable section
open Finset
open scoped Classical
namespace Pattern
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def word {n} (p : Perm n) : Word := fun i => if h : i < n then (p ⟨i,h⟩).val else 0

lemma word_at {n i} (p : Perm n) (h : i < n) : word p i = (p ⟨i,h⟩).val :=
  dif_pos h

section
variable {α : Type} [LinearOrder α] {n : ℕ} (f : Fin n → α) (hf : Function.Injective f)

def rank : Perm n :=
  let e := Equiv.ofInjective f hf
  let s := Fintype.orderIsoFinOfCardEq (Set.range f)
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin n))
  e.trans s.symm.toEquiv

lemma rank_lt (i j : Fin n) : rank f hf i < rank f hf j ↔ f i < f j := by
  let e := Equiv.ofInjective f hf
  let s := Fintype.orderIsoFinOfCardEq (Set.range f)
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin n))
  change s.symm (e i) < s.symm (e j) ↔ _
  rw [s.symm.lt_iff_lt]
  rfl
end

def mean (n) (F : Perm n → ℂ) := (∑ p, F p) / (n.factorial : ℂ)

lemma mean_const (n) (c : ℂ) : mean n (fun _ => c) = c := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp [mean, Perm, Fintype.card_perm]
  field_simp

lemma mean_comm {a b} (F : Perm a → Perm b → ℂ) :
    mean a (fun p => mean b (F p)) = mean b (fun q => mean a (fun p => F p q)) := by
  simp only [mean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_comm]
  ring

lemma mean_right {a} (F : Perm a → ℂ) (g : Perm a) :
    mean a (fun p => F (p*g)) = mean a F := by
  unfold mean
  rw [show (∑ p, F (p*g)) = ∑ p, F p from Equiv.sum_comp (Equiv.mulRight g) F]

lemma mean_left {a} (F : Perm a → ℂ) (g : Perm a) :
    mean a (fun p => F (g*p)) = mean a F := by
  unfold mean
  rw [show (∑ p, F (g*p)) = ∑ p, F p from Equiv.sum_comp (Equiv.mulLeft g) F]

lemma mean_prod {a b} (F : Perm a → ℂ) (G : Perm b → ℂ) :
    mean a (fun p => mean b (fun q => F p * G q)) = mean a F * mean b G := by
  simp only [mean, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul]
  ring

def block {a b} (p : Perm a) (q : Perm b) : Perm (a+b) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr p q).trans finSumFinEquiv)

lemma blockL {a b} (p : Perm a) (q : Perm b) (i : Fin a) :
    block p q (i.castAdd b) = (p i).castAdd b := by
  rw [← finSumFinEquiv_apply_left]
  simp [block]

lemma blockR {a b} (p : Perm a) (q : Perm b) (i : Fin b) :
    block p q (i.natAdd a) = (q i).natAdd a := by
  rw [← finSumFinEquiv_apply_right]
  simp [block]

lemma arrange {a b} (s : Perm (a+b)) : ∃ l : Perm a, ∃ r : Perm b, ∀ (p : Perm a) (q : Perm b),
    Same a (word (s * block p q)) (word (l * p)) ∧
    Same b (drop (word (s * block p q)) a) (word (r * q)) := by
  let f : Fin a → Fin (a+b) := fun i => s (i.castAdd b)
  let g : Fin b → Fin (a+b) := fun i => s (i.natAdd a)
  have hf : Function.Injective f := by
    intro i j e
    exact Fin.ext (congrArg (@Fin.val (a+b)) (s.injective e))
  have hg : Function.Injective g := by
    intro i j e
    have h : a+i.val = a+j.val := congrArg Fin.val (s.injective e)
    exact Fin.ext (Nat.add_left_cancel h)
  refine ⟨rank f hf,rank g hg,fun p q => ⟨?_,?_⟩⟩
  · intro i j hi hj
    rw [word_at _ (by omega),word_at _ (by omega),word_at _ hi,word_at _ hj]
    change s (block p q (Fin.castAdd b ⟨i,hi⟩)) < s (block p q (Fin.castAdd b ⟨j,hj⟩)) ↔
      rank f hf (p ⟨i,hi⟩) < rank f hf (p ⟨j,hj⟩)
    rw [blockL,blockL,rank_lt]
  · intro i j hi hj
    unfold drop
    rw [word_at _ (by omega),word_at _ (by omega),word_at _ hi,word_at _ hj]
    change s (block p q (Fin.natAdd a ⟨i,hi⟩)) < s (block p q (Fin.natAdd a ⟨j,hj⟩)) ↔
      rank g hg (q ⟨i,hi⟩) < rank g hg (q ⟨j,hj⟩)
    rw [blockR,blockR,rank_lt]
end Pattern
