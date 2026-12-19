import Clusters
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Order.Preorder.Finite

noncomputable section
open Finset
open scoped Classical
namespace P2143
open Pattern

def Increasing (w : Word) (s : Finset ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → w i < w j

def Witness (w : Word) (n : ℕ) :=
  ∃ s : Finset ℕ, s ⊆ range n ∧ n ≤ 3 * s.card ∧ Increasing w s ∧
     ∀ i ∈ s, w i ≤ w (n-1)

lemma extend_chain {w : Word} {n m : ℕ} (hm : Witness w m)
    (h : m < n) (hle : n ≤ m+3) (hlt : w (m-1) < w (n-1)) : Witness w n := by
  obtain ⟨s,hs,hsz,hi,hl⟩ := hm
  have hsmall : ∀ i ∈ s, i < m := fun i e => mem_range.mp (hs e)
  have hno : n-1 ∉ s := fun a => by have := hsmall _ a; omega
  refine ⟨insert (n-1) s, ?_, ?_, ?_, ?_⟩
  · intro i ei
    rw [mem_range]
    rcases mem_insert.mp ei with e|e
    · omega
    · have := hsmall _ e; omega
  · rw [card_insert_of_notMem hno]; omega
  · intro i ei j ej ij
    rcases mem_insert.mp ei with e|e
    · rcases mem_insert.mp ej with a|a
      · omega
      · have := hsmall _ a; omega
    · rcases mem_insert.mp ej with a|a
      · rw [a]; exact (hl i e).trans_lt hlt
      · exact hi i e j a ij
  · intro i ei
    rcases mem_insert.mp ei with e|e
    · rw [e]
    · exact (hl i e).trans hlt.le

lemma witness (t : ℂ) (w : Word) (n : ℕ) (h : R t w n ≠ 0) : Witness w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => exact False.elim (h rfl)
    | m+4 =>
      have hx : Hit (drop w m) := by
        by_contra he
        have hh : ¬Ends w (m+4) := mt (ends4 w m).mp he
        exact h (by rw [R,act,if_neg hh,zero_mul])
      by_cases hm : m = 0
      · subst m
        have e : w 0 < w 3 := by simpa using hx.2.1
        refine ⟨{0,3},by decide,by simp,?_,?_⟩
        · intro i a j b c; simp at a b
          rw [show i = 0 by omega, show j = 3 by omega]
          exact e
        · intro i a; simp at a
          rcases a with rfl|rfl
          · exact e.le
          · exact le_rfl
      by_cases h₂ : R t w (m+2) = 0
      · have h₁ : R t w (m+1) ≠ 0 := by
          intro e; apply h; rw [R,if_neg hm,h₂,e]; ring
        exact extend_chain (ih (m+1) (by omega) h₁) (by omega) (by omega) (by
          simpa [drop] using hx.2.1)
      · exact extend_chain (ih (m+2) (by omega) h₂) (by omega) (by omega) (by
          simpa [drop] using hx.1.trans hx.2.1)

lemma mono_count {n : ℕ} (s : Finset (Fin n)) :
    (#{p : Perm n | StrictMono (fun x : s => p x.val)}) * s.card.factorial ≤ n.factorial := by
  let U := {p : Perm n // StrictMono (fun x : s => p x.val)}
  let enc : U × Equiv.Perm s → Perm n :=
    fun a => a.1.val * Equiv.Perm.ofSubtype a.2
  have inj : Function.Injective enc := by
    rintro ⟨p,a⟩ ⟨q,b⟩ he
    change p.val * Equiv.Perm.ofSubtype a = q.val * Equiv.Perm.ofSubtype b at he
    have hx (i : s) : p.val (a i).val = q.val (b i).val := by
      have e := DFunLike.congr_fun he i.val
      simp only [Equiv.Perm.mul_apply,Equiv.Perm.ofSubtype_apply_of_mem _ i.property] at e
      exact e
    have hy (i : s) : q.val (b (a.symm i)).val = p.val i.val := by
      rw [← hx,Equiv.apply_symm_apply]
    have hinc : StrictMono (fun i : s => b (a.symm i)) := by
      intro i j hij
      apply q.property.lt_iff_lt.mp
      change q.val (b (a.symm i)).val < q.val (b (a.symm j)).val
      rw [hy,hy]
      exact p.property hij
    have ab : b = a := by
      ext i : 1
      have e := congrFun hinc.eq_id (a i)
      simpa using e
    subst b
    have pq : p = q := Subtype.ext (mul_right_cancel he)
    rw [pq]
  have h := Fintype.card_le_of_injective enc inj
  have hc : Fintype.card U = #{p : Perm n | StrictMono (fun x : s => p x.val)} :=
    Fintype.card_subtype _
  rw [Fintype.card_prod,hc,Fintype.card_perm,Fintype.card_coe,Fintype.card_perm,
    Fintype.card_fin] at h
  exact h

lemma increasing_count {n : ℕ} (s : Finset ℕ) (hs : s ⊆ range n) :
    #{p : Perm n | Increasing (word p) s} * s.card.factorial ≤ n.factorial := by
  let h : ∀ i ∈ s, i < n := fun i hi => mem_range.mp (hs hi)
  have b := mono_count (s.attachFin h)
  rw [card_attachFin] at b
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) b
  intro p hp
  have e := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i j ij
  have z := e _ ((mem_attachFin h).mp i.property) _ ((mem_attachFin h).mp j.property) ij
  rw [word_at _ i.val.isLt,word_at _ j.val.isLt] at z
  exact z
end P2143
