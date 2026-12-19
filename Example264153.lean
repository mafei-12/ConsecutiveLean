import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/- Local.lean -/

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
end


/- Rank.lean -/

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
end


/- Cancel.lean -/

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
end


/- EGF.lean -/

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
end


/- Colors.lean -/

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
end


/- Radius.lean -/

/-! A finite Taylor radius and an obstruction to entire continuation of the
actual reciprocal function on a neighbourhood of zero. -/
noncomputable section
open Finset PowerSeries Filter FormalMultilinearSeries
open scoped Classical Topology NNReal ENNReal
namespace Pattern

def expansion (f : PowerSeries ℂ) := ofScalars ℂ (fun n => coeff n f)

theorem reciprocal_norm (n : ℕ) :
    ‖coeff n avoidance⁻¹‖ = (tileCount n : ℝ) / n.factorial := by
  rw [reciprocal_coeff]
  simp [norm_pow]

lemma filter_bound {n} (p : Perm n → Prop) [DecidablePred p] :
    (#{i | p i} : ℕ) ≤ n.factorial := by
  simpa [Perm, Fintype.card_perm] using (card_filter_le (univ : Finset (Perm n)) p)

lemma radius_lower (f : PowerSeries ℂ) (h : ∀ n, ‖coeff n f‖ ≤ 1) :
    1 ≤ (expansion f).radius := by
  have ha : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (expansion f).radius := by
    apply le_radius_of_bound _ 1
    intro n
    simpa only [expansion, ofScalars_norm, NNReal.coe_one,one_pow,mul_one] using h n
  simpa using ha

lemma radius_A : 1 ≤ (expansion avoidance).radius := by
  apply radius_lower
  intro n
  have h : avoidCount n ≤ n.factorial := filter_bound _
  simp only [avoidance,coeff_mk,norm_div,Complex.norm_natCast]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

theorem radius_omega_lower : 1 ≤ (expansion avoidance⁻¹).radius := by
  apply radius_lower
  intro n
  have h : tileCount n ≤ n.factorial := filter_bound _
  rw [reciprocal_norm]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

theorem lower_subsequence (k : ℕ) :
    1 ≤ ‖coeff (8*k+9) avoidance⁻¹‖ * (8:ℝ)^(8*k+9) := by
  rw [reciprocal_norm, div_mul_eq_mul_div, le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast count_bound k

theorem radius_le_eight : (expansion avoidance⁻¹).radius ≤ 8 := by
  by_contra! h
  have he : ((8:ℝ≥0) : ℝ≥0∞) < (expansion avoidance⁻¹).radius := by simpa using h
  have hs := (expansion avoidance⁻¹).summable_norm_mul_pow he
  have ev := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨k,hk⟩ := eventually_atTop.mp ev
  have hu : ‖coeff (8*k+9) avoidance⁻¹‖ * (8:ℝ)^(8*k+9) < 1 := by
    simpa [expansion, ofScalars_norm] using hk (8*k+9) (by omega)
  exact (lower_subsequence k).not_gt hu

def egf (z : ℂ) : ℂ := ∑' n : ℕ, (avoidCount n : ℂ) / n.factorial * z^n

lemma absolute (f : PowerSeries ℂ) {z : ℂ}
    (h : z ∈ Metric.eball 0 (expansion f).radius) :
    Summable (fun n : ℕ => ‖coeff n f * z^n‖) := by
  simpa only [expansion, ofScalars_apply_eq, smul_eq_mul] using
    (expansion f).summable_norm_apply h

lemma product_near :
    ∀ᶠ z : ℂ in 𝓝 0, egf z * (expansion avoidance⁻¹).sum z = 1 := by
  have h1 := Metric.eball_mem_nhds (0:ℂ) (lt_of_lt_of_le zero_lt_one radius_A)
  have h2 := Metric.eball_mem_nhds (0:ℂ) (lt_of_lt_of_le zero_lt_one radius_omega_lower)
  filter_upwards [h1,h2] with z hz hw
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (absolute avoidance hz) (absolute avoidance⁻¹ hw)
  have hh : (expansion avoidance⁻¹).sum z = ∑' n, coeff n avoidance⁻¹ * z^n := by
    simp only [expansion,FormalMultilinearSeries.sum,ofScalars_apply_eq,smul_eq_mul]
  rw [hh, show egf z = ∑' n, coeff n avoidance * z^n by simp only [egf,avoidance,coeff_mk], h]
  have ht (n : ℕ) :
      ∑ ij ∈ antidiagonal n, (coeff ij.1 avoidance * z^ij.1) *
        (coeff ij.2 avoidance⁻¹ * z^ij.2) = coeff n (1 : PowerSeries ℂ) * z^n := by
    have hm : avoidance * avoidance⁻¹ = 1 := by rw [reciprocal,product_eq]
    rw [← hm,coeff_mul,sum_mul]
    apply sum_congr rfl
    intro ij hij
    have e := mem_antidiagonal.mp hij
    rw [← e,pow_add]
    ring
  simp_rw [ht,coeff_one]
  simp

theorem reciprocal_germ :
    HasFPowerSeriesAt (fun z => (egf z)⁻¹) (expansion avoidance⁻¹) 0 := by
  apply ((expansion avoidance⁻¹).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le radius_omega_lower)).hasFPowerSeriesAt.congr
  filter_upwards [product_near] with z hz
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hz)

/-- Negative answer to Elizalde--Noy, Question 7.2, for 264153. -/
theorem no_entire_extension :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ᶠ z in 𝓝 (0:ℂ), f z = (egf z)⁻¹ := by
  rintro ⟨f,hf,he⟩
  have ha := hf.hasFPowerSeriesOnBall 0 (R := 1) zero_lt_one
  have e := ha.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually reciprocal_germ he
  have h := ha.r_le
  rw [e] at h
  have h' := h.trans radius_le_eight
  norm_num at h'

end Pattern
end
