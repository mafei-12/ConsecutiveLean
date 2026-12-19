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
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Order.Preorder.Finite
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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


/- Weighted.lean -/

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
end


/- Clusters.lean -/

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
end


/- LongChain.lean -/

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
end


/- Entire.lean -/

/-! An unconditional bound on the order of the reciprocal for all u.
The chain has length at least n/3. The constant in the exponential is coarse. -/
noncomputable section
open Finset PowerSeries FormalMultilinearSeries
open scoped Classical NNReal ENNReal
namespace P2143
open Pattern

def M (t : ℂ) : ℝ := 1 + 3*‖t‖
lemma one_M (t : ℂ) : 1 ≤ M t := by unfold M; simp

lemma R_bound (t : ℂ) (w : Word) (n : ℕ) : ‖R t w n‖ ≤ M t ^ n := by
  have h := one_M t
  have hm : 0 ≤ M t := by linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => rw [R,norm_zero]; positivity
    | m+4 =>
      have ha : ‖act t w (m+4)‖ ≤ ‖t‖ := by
        unfold act; split <;> simp
      have hb : ‖(if m=0 then (1:ℂ) else 0)‖ ≤ M t ^ (m+3) := by
        apply le_trans _ (one_le_pow₀ h); split <;> simp
      have hu (i : ℕ) (hi : i ≤ m+3) : ‖R t w i‖ ≤ M t ^ (m+3) :=
        (ih i (by omega)).trans (pow_le_pow_right₀ h hi)
      rw [R,norm_mul]
      apply le_trans (mul_le_mul ha (norm_add_le _ _) (norm_nonneg _) (norm_nonneg t))
      have hx := (norm_add_le _ _).trans (add_le_add hb (hu (m+2) (by omega)))
      apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hx (hu (m+1) (by omega))) (norm_nonneg t))
      rw [pow_succ _ (m+3)]
      have e : 3 * ‖t‖ ≤ M t := by unfold M; linarith
      nlinarith [mul_le_mul_of_nonneg_left e (pow_nonneg hm (m+3))]

def major (t : ℂ) (r : ℝ) := Real.exp ((1 + M t * r * 2)^3)

lemma local_bound (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (w : Word) (n : ℕ) :
    ‖R t w n‖ * r^n * 2^n ≤
      ∑ s ∈ (range n).powerset, if Increasing w s then (s.card.factorial : ℝ)*major t r else 0 := by
  have hm : 0 ≤ M t := by unfold M; positivity
  have pos : 0 ≤ major t r := (Real.exp_pos _).le
  by_cases h : R t w n = 0
  · rw [h,norm_zero,zero_mul,zero_mul]
    apply sum_nonneg; intros; split <;> positivity
  obtain ⟨s,hs,hsize,hi,_⟩ := witness t w n h
  apply le_trans _ (single_le_sum (f := fun a : Finset ℕ =>
      if Increasing w a then (a.card.factorial : ℝ)*major t r else 0)
      (fun _ _ => by split <;> positivity) (mem_powerset.mpr hs))
  rw [if_pos hi]
  let K := 1 + M t * r * 2
  have hK : 1 ≤ K := by dsimp [K]; exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ M t ^ n * r^n * 2^n := by
      gcongr; exact R_bound t w n
    _ = (M t * r * 2)^n := by simp [mul_pow]
    _ ≤ K ^ n := by gcongr; dsimp [K]; linarith
    _ ≤ K ^ (3*s.card) := pow_le_pow_right₀ hK hsize
    _ ≤ _ := by
      rw [pow_mul, mul_comm (s.card.factorial : ℝ)]
      exact (div_le_iff₀ (by positivity : 0 < (s.card.factorial : ℝ))).mp
        (Real.pow_div_factorial_le_exp (K^3) (by positivity) s.card)

lemma global_bound (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    ‖coeff n (clusters t)‖ * r^n ≤ major t r := by
  have hc := (Real.exp_pos ((1 + M t * r * 2)^3)).le
  change 0 ≤ major t r at hc
  have hs (s : Finset ℕ) (es : s ∈ (range n).powerset) :
      (∑ p : Perm n, if Increasing (word p) s then (s.card.factorial : ℝ)*major t r else 0)
      ≤ (n.factorial : ℝ)*major t r := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hc
    exact_mod_cast increasing_count s (mem_powerset.mp es)
  have hu := sum_le_sum (s := (univ : Finset (Perm n)))
    (fun p _ => local_bound t r hr (word p) n)
  rw [sum_comm] at hu
  have hv := hu.trans (sum_le_sum hs)
  rw [sum_const,card_powerset,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← sum_mul,← sum_mul,mul_comm ((2 : ℝ)^n)] at hv
  have ht := le_of_mul_le_mul_right hv (by positivity)
  rw [clusters,coeff_mk,avg,mean,norm_div,Complex.norm_natCast,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity),mul_comm (major t r)]
  exact (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ht

theorem entire_radius (u : ℂ) :
    (expansion (occurrenceEGF u)⁻¹).radius = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  let p := expansion (occurrenceEGF u)⁻¹
  apply p.le_radius_of_bound (max (max ‖p 0‖ (‖p 1‖ * (r:ℝ))) (major (u-1) r))
  intro n
  change ‖p n‖ * (r:ℝ)^n ≤ _
  match n with
  | 0 => simpa only [pow_zero,mul_one] using
      (le_max_left ‖p 0‖ (‖p 1‖ * (r:ℝ))).trans (le_max_left _ (major (u-1) r))
  | 1 => simpa only [pow_one] using
      (le_max_right ‖p 0‖ (‖p 1‖ * (r:ℝ))).trans (le_max_left _ (major (u-1) r))
  | k+2 =>
    apply le_trans _ (le_max_right _ _)
    simp only [p,expansion,ofScalars_norm,weighted_inverse,map_sub,coeff_one,coeff_X]
    simpa using global_bound (u-1) r r.coe_nonneg (k+2)

end P2143
end


/- Growth.lean -/

noncomputable section
open PowerSeries FormalMultilinearSeries
open scoped Classical NNReal ENNReal
namespace P2143
open Pattern

def omegaFun (u : ℂ) : ℂ → ℂ := (expansion (occurrenceEGF u)⁻¹).sum

theorem entire (u : ℂ) : Differentiable ℂ (omegaFun u) := by
  intro z
  have h := (expansion (occurrenceEGF u)⁻¹).hasFPowerSeriesOnBall
    (by rw [entire_radius]; exact ENNReal.zero_lt_top)
  have a : z ∈ Metric.eball (0:ℂ) (expansion (occurrenceEGF u)⁻¹).radius := by
    rw [entire_radius]; simp
  exact (h.analyticAt_of_mem a).differentiableAt

def piece (t z : ℂ) (n : ℕ) : ℂ := coeff n (clusters t) * z^n

lemma major_piece (t z : ℂ) (n : ℕ) :
    ‖piece t z n‖ ≤ major t (2*‖z‖) * (1/2:ℝ)^n := by
  have h := global_bound t (2*‖z‖) (by positivity) n
  rw [piece,norm_mul,norm_pow,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [mul_pow] at h
  convert! h using 1
  ring

lemma major_sum (t z : ℂ) : HasSum (fun n : ℕ => major t (2*‖z‖) * (1/2:ℝ)^n)
    (2*major t (2*‖z‖)) := by
  convert! (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_left (major t (2*‖z‖)) using 1
  ring

lemma piece_summable (t z : ℂ) : Summable (fun n => ‖piece t z n‖) :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (major_piece t z) (major_sum t z).summable

lemma omega_formula (u z : ℂ) : omegaFun u z = 1 - z - ∑' n, piece (u-1) z n := by
  have e : HasSum (fun n : ℕ => coeff n (occurrenceEGF u)⁻¹ * z^n)
      (1 - z - ∑' n, piece (u-1) z n) := by
    have h := ((hasSum_ite_eq (0:ℕ) (1:ℂ)).sub (hasSum_ite_eq (1:ℕ) z)).sub
      (piece_summable (u-1) z).of_norm.hasSum
    convert! h using 1
    funext n
    rw [weighted_inverse,map_sub,map_sub,coeff_one,coeff_X]
    unfold piece
    by_cases a : n = 0
    · subst n; simp
    by_cases b : n = 1
    · subst n; simp; ring
    simp [a,b]
  simpa only [omegaFun,expansion,FormalMultilinearSeries.sum,ofScalars_apply_eq,smul_eq_mul]
    using e.tsum_eq

/-- A global cubic exponential upper bound, uniform in the direction of z. -/
theorem cubic_bound (u z : ℂ) :
    ‖omegaFun u z‖ ≤ 1 + ‖z‖ + 2*Real.exp ((1 + (1 + 3*‖u-1‖) * (2*‖z‖) * 2)^3) := by
  rw [omega_formula]
  apply le_trans (norm_sub_le _ _)
  apply add_le_add
  · simpa using norm_sub_le (1:ℂ) z
  · apply le_trans (norm_tsum_le_tsum_norm (piece_summable (u-1) z))
    exact hasSum_le (major_piece (u-1) z) (piece_summable (u-1) z).hasSum (major_sum (u-1) z)
end P2143
end


/- Germ.lean -/

noncomputable section
open Finset PowerSeries FormalMultilinearSeries
open scoped Classical NNReal ENNReal Topology
namespace P2143
open Pattern

def labelled (u z : ℂ) : ℂ :=
  ∑' n : ℕ, ((∑ p : Perm n, u ^ hits (word p) n) / n.factorial) * z^n

lemma labelled_pos (u : ℂ) : 0 < (expansion (occurrenceEGF u)).radius := by
  let K : ℝ≥0 := 1 + ‖u‖₊
  have hK : 1 ≤ (K : ℝ) := by simp [K]
  have kp : 0 < K := by unfold K; positivity
  refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ↑(K⁻¹) by positivity) ?_
  apply le_radius_of_bound _ 1
  intro n
  have h (p : Perm n) : ‖u ^ hits (word p) n‖ ≤ (K : ℝ)^n := by
    have hs : hits (word p) n ≤ n := by
      simpa [hits] using card_filter_le (range n) (fun m => Ends (word p) (m+1))
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (show ‖u‖ ≤ (K:ℝ) by simp [K]) _).trans
      (pow_le_pow_right₀ hK hs)
  have ht := (norm_sum_le _ _).trans (sum_le_sum (s := (univ : Finset (Perm n))) (fun p _ => h p))
  simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at ht
  simp only [expansion,ofScalars_norm,occurrenceEGF,coeff_mk,norm_div,Complex.norm_natCast,
    NNReal.coe_inv,inv_pow,← div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity),one_mul,div_le_iff₀ (by positivity),mul_comm]
  exact ht

theorem actual_inverse (u : ℂ) : ∀ᶠ z : ℂ in 𝓝 0, omegaFun u z = (labelled u z)⁻¹ := by
  have h1 := Metric.eball_mem_nhds (0:ℂ) (labelled_pos u)
  filter_upwards [h1] with z hz
  apply eq_inv_of_mul_eq_one_left
  let a := occurrenceEGF u
  have hw : z ∈ Metric.eball (0:ℂ) (expansion a⁻¹).radius := by rw [entire_radius]; simp
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (absolute a⁻¹ hw) (absolute a hz)
  have hh : omegaFun u z = ∑' n, coeff n a⁻¹ * z^n := by
    simp only [omegaFun,a,expansion,FormalMultilinearSeries.sum,ofScalars_apply_eq,smul_eq_mul]
  rw [hh, show labelled u z = ∑' n, coeff n a * z^n by
    simp only [a,labelled,occurrenceEGF,coeff_mk], h]
  have hm : a⁻¹ * a = 1 := by
    have e : a = series (u-1) := by
      ext n; simp only [a,occurrenceEGF, series, coeff_mk, avg, mean, weight]
    rw [e,inverse,mul_comm,product]
  have ht (n : ℕ) :
      ∑ ij ∈ antidiagonal n, (coeff ij.1 a⁻¹ * z^ij.1) * (coeff ij.2 a * z^ij.2)
        = coeff n (1 : PowerSeries ℂ) * z^n := by
    rw [← hm,coeff_mul,sum_mul]
    apply sum_congr rfl
    intro ij hij
    rw [← mem_antidiagonal.mp hij,pow_add]
    ring
  simp_rw [ht,coeff_one]
  simp

end P2143
end


/- Tower.lean -/

/-! Asymptotic scales exp(-n x) with polynomial coefficients in x.
The definition uses genuine limits on the real axis. -/
noncomputable section
open Filter Polynomial Real Finset
open scoped Topology
namespace LogScale
abbrev Row := ℕ → ℝ[X]
abbrev Fn := ℝ → ℝ

def remainder (f : Fn) (P : Row) : ℕ → Fn
  | 0 => fun x => f x - (P 0).eval x
  | n+1 => fun x => exp x * remainder f P n x - (P (n+1)).eval x

def Expansion (f : Fn) (P : Row) : Prop :=
  ∀ n, Tendsto (remainder f P n) atTop (𝓝 0)

variable {f g : Fn} {P Q : Row}

lemma Expansion.add (h : Expansion f P) (k : Expansion g Q) :
    Expansion (fun x => f x + g x) (fun n => P n + Q n) := by
  intro n
  have e : remainder (fun x => f x + g x) (fun n => P n + Q n) n =
      fun x => remainder f P n x + remainder g Q n x := by
    induction n with
    | zero => funext; simp [remainder]; ring
    | succ n ih => funext; simp only [remainder,ih,eval_add]; ring
  rw [e]
  simpa using (h n).add (k n)

lemma Expansion.const_mul (h : Expansion f P) (c : ℝ) :
    Expansion (fun x => c * f x) (fun n => C c * P n) := by
  intro n
  have e : remainder (fun x => c * f x) (fun n => C c * P n) n =
      fun x => c * remainder f P n x := by
    induction n with
    | zero => funext; simp [remainder]; ring
    | succ n ih => funext; simp only [remainder,ih,eval_mul,eval_C]; ring
  rw [e]
  simpa using (h n).const_mul c

lemma expand_zero : Expansion (fun _ => 0) (fun _ => 0) := by
  intro n
  have h : remainder (fun _ => 0) (fun _ => 0) n = fun _ => 0 := by
    induction n with
    | zero => simp [remainder]
    | succ n ih => simp [remainder,ih]
  rw [h]
  exact tendsto_const_nhds

lemma expand_sum {ι : Type} (S : Finset ι) (F : ι → Fn) (A : ι → Row)
    (h : ∀ i, Expansion (F i) (A i)) :
    Expansion (fun x => ∑ i ∈ S, F i x) (fun n => ∑ i ∈ S, A i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using expand_zero
  | @insert a S ha ih => simp only [sum_insert ha]; exact (h a).add ih

def shift (P : Row) (j n : ℕ) : ℝ[X] := if j ≤ n then P (n-j) else 0

lemma Expansion.down (h : Expansion f P) :
    Expansion (fun x => f x / exp x) (shift P 1) := by
  have b : remainder (fun x => f x / exp x) (shift P 1) 0 = fun x => f x / exp x := by
    simp [remainder,shift]
  intro n
  cases n with
  | zero =>
    rw [b]
    have z := ((h 0).div_atTop Real.tendsto_exp_atTop).add (P 0).tendsto_div_exp_atTop
    simp only [zero_add] at z
    apply z.congr
    intro x
    simp only [remainder]; ring
  | succ n =>
    have e : remainder (fun x => f x / exp x) (shift P 1) (n+1) = remainder f P n := by
      induction n with
      | zero =>
        funext x
        simp [shift,remainder]
        field_simp
      | succ n ih =>
        funext x
        rw [remainder,ih]
        simp [remainder,shift]
    rw [e]
    exact h n

lemma Expansion.divide (h : Expansion f P) (j : ℕ) :
    Expansion (fun x => f x / exp x ^ j) (shift P j) := by
  induction j with
  | zero => simpa [shift,show shift P 0 = P by funext n; simp [shift]] using h
  | succ j ih =>
    have eq : shift (shift P j) 1 = shift P (j+1) := by
      funext n
      unfold shift
      split_ifs <;> first | rfl | omega | congr 1; omega
    have he : (fun x => f x / exp x ^ (j+1)) = fun x => f x / exp x ^ j / exp x := by
      funext x; rw [pow_succ]; ring
    rw [he,← eq]
    exact ih.down

lemma poly_zero (p : ℝ[X]) (hp : Tendsto (fun x : ℝ => p.eval x) atTop (𝓝 0)) : p = 0 := by
  have le : p.degree ≤ 0 := le_of_not_gt fun h =>
    not_tendsto_atTop_of_tendsto_nhds hp.abs ((p.abs_tendsto_atTop_iff).mpr h)
  have e := eq_C_of_degree_le_zero le
  rw [e] at hp ⊢
  simp only [eval_C] at hp
  rw [tendsto_nhds_unique tendsto_const_nhds hp, map_zero]

lemma Expansion.vanish (h : Expansion f P) (hz : ∀ᶠ x in atTop, f x = 0) (n : ℕ) : P n = 0 := by
  have hr (m : ℕ) : P m = 0 ∧ ∀ᶠ x in atTop, remainder f P m x = 0 := by
    induction m with
    | zero =>
      have a := h 0
      have e : P 0 = 0 := by
        apply poly_zero
        have b := a.neg
        rw [neg_zero] at b
        apply b.congr'
        filter_upwards [hz] with x hx
        simp [remainder,hx]
      exact ⟨e,by simpa [remainder,e] using hz⟩
    | succ m ih =>
      have e : P (m+1) = 0 := by
        apply poly_zero
        have b := (h (m+1)).neg
        rw [neg_zero] at b
        apply b.congr'
        filter_upwards [ih.2] with x hx
        simp [remainder,hx]
      refine ⟨e,?_⟩
      filter_upwards [ih.2] with x hx
      simp [remainder,hx,e]
  exact (hr n).1
end LogScale
end


/- Obstruction.lean -/

/-! Obstruction to polynomial-coefficient Euler equations.
Write r = exp (2 x). An Ore operator in r and r d/dr becomes, after
dividing by the largest exponential, a sum exp(-j x) B_j(d/dx).
The analytic input is explicitly required, not postulated. -/

noncomputable section
open Filter Polynomial Real Finset
namespace LogScale

def jet (P : Row) : ℕ → Row
  | 0 => P
  | i+1 => fun n => derivative (jet P i n) - C (n:ℝ) * jet P i n

def action (p : ℝ[X]) (f : Fn) (x : ℝ) : ℝ :=
  ∑ i ∈ range (p.natDegree + 1), p.coeff i * iteratedDeriv i f x

def actRow (p : ℝ[X]) (P : Row) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (p.natDegree + 1), C (p.coeff i) * jet P i n

def Equation (f : Fn) (B : ℕ → ℝ[X]) (d : ℕ) : Prop :=
  ∀ᶠ x in atTop, (∑ j ∈ range (d+1), action (B j) f x / exp x ^ j) = 0

def SmoothExpansion (f : Fn) (P : Row) : Prop :=
  ∀ i, Expansion (iteratedDeriv i f) (jet P i)

lemma SmoothExpansion.action_exp {f : Fn} {P : Row} (hf : SmoothExpansion f P) (p : ℝ[X]) :
    Expansion (action p f) (actRow p P) :=
  expand_sum _ (fun i x => p.coeff i * iteratedDeriv i f x)
    (fun i n => C (p.coeff i) * jet P i n) (fun i => (hf i).const_mul _)

lemma SmoothExpansion.recursion {f : Fn} {P : Row} (hf : SmoothExpansion f P)
    {B : ℕ → ℝ[X]} {d} (he : Equation f B d) (n : ℕ) :
    (∑ j ∈ range (d+1), shift (actRow (B j) P) j n) = 0 :=
  (expand_sum (range (d+1)) (fun j x => action (B j) f x / exp x ^ j)
    (fun j => shift (actRow (B j) P) j)
    (fun j => (hf.action_exp (B j)).divide j)).vanish he n

lemma jet_coeff (P : Row) (n k i : ℕ) (h : ∀ m > k, (P n).coeff m = 0) :
    (jet P i n).coeff k = (-(n:ℝ))^i * (P n).coeff k := by
  induction i generalizing k with
  | zero => simp [jet]
  | succ i ih =>
    simp only [jet,coeff_sub,coeff_derivative,coeff_C_mul,ih k h,
      ih (k+1) (fun m hm => h m (by omega)), h (k+1) (by omega),pow_succ]
    ring

lemma top_action (p : ℝ[X]) (P : Row) (n k : ℕ) (h : ∀ m > k, (P n).coeff m = 0) :
    (actRow p P n).coeff k = p.eval (-(n:ℝ)) * (P n).coeff k := by
  simp only [actRow,finsetSum_coeff,coeff_C_mul,jet_coeff P n k _ h]
  rw [eval_eq_sum_range,sum_mul]
  simp only [mul_assoc]

/-- New logarithmic degree at scale n forces -n to be an indicial root. -/
theorem indicial_root {f : Fn} {P : Row} (hf : SmoothExpansion f P)
    {B : ℕ → ℝ[X]} {d} (he : Equation f B d) (n k : ℕ)
    (h : ∀ m ≤ n, ∀ l > k, (P m).coeff l = 0)
    (hprev : ∀ m < n, (P m).coeff k = 0) (hc : (P n).coeff k ≠ 0) :
    (B 0).eval (-(n:ℝ)) = 0 := by
  have e := congrArg (fun p : ℝ[X] => p.coeff k) (hf.recursion he n)
  simp only [finsetSum_coeff,coeff_zero] at e
  rw [sum_eq_single_of_mem 0 (by simp) (by
    intro j hj hne
    unfold shift
    split
    · rw [top_action _ _ _ _ (h _ (by omega)),hprev _ (by omega),mul_zero]
    · exact coeff_zero _)] at e
  simp only [shift,zero_le,if_true,Nat.sub_zero,top_action _ _ _ _ (h n le_rfl)] at e
  exact (mul_eq_zero.mp e).resolve_right hc

/-- With infinitely many record degrees no nontrivial equation is possible. -/
theorem obstruction {f : Fn} {P : Row} (hf : SmoothExpansion f P)
    (bound : ∀ n k, n < 2*k → (P n).coeff k = 0)
    (diag : ∀ k, (P (2*k)).coeff k ≠ 0) (B : ℕ → ℝ[X]) (d : ℕ) (hB : B 0 ≠ 0) :
    ¬ Equation f B d := by
  intro he
  apply hB
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun k : ℕ => -((↑(2*k) : ℝ))) := by
    intro i j e
    have eq : 2*i = 2*j := by exact_mod_cast neg_injective e
    omega
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨k,rfl⟩
  simp only [Set.mem_ofPred_eq,eval_zero]
  exact indicial_root hf he (2*k) k (fun m hm l hl => bound m l (by omega))
    (fun m hm => bound m k hm) (diag k)

end LogScale
end


/- Bridge.lean -/

/-! Conditional bridge only. This file does NOT postulate the Mellin expansion.
The two unrestricted conclusions for 2143 are in Germ and Growth. -/
noncomputable section
open Real Finset Polynomial LogScale
namespace P2143

/-- The real normalized function for avoidance, with r = exp(2x). -/
def normalized (x : ℝ) : ℝ :=
  let r := exp (2*x)
  r^2 * exp (-(r^3)/6) * ((omegaFun 0 (-(r:ℂ))).re - 1 - r)

/-- U k j is the polynomial multiplying exp(-(2k+3j)x) in layer k. -/
def grouped (U : ℕ → ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), if 2*i+3*j = n then U i j else 0

def LayerBounds (U : ℕ → ℕ → ℝ[X]) : Prop :=
  (∀ i j k, i < k → (U i j).coeff k = 0) ∧
  ∀ i, (U i 0).coeff i = (-6:ℝ)^i / i.factorial

lemma lower_layers {U : ℕ → ℕ → ℝ[X]} (hu : LayerBounds U)
    (n k : ℕ) (hn : n < 2*k) : (grouped U n).coeff k = 0 := by
  simp only [grouped,finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  split
  · exact hu.1 i j k (by omega)
  · exact coeff_zero _

lemma leading_log {U : ℕ → ℕ → ℝ[X]} (hu : LayerBounds U) (k : ℕ) :
    (grouped U (2*k)).coeff k = (-6:ℝ)^k / k.factorial := by
  simp only [grouped,finsetSum_coeff]
  rw [sum_eq_single_of_mem k (by rw [mem_range]; omega) (by
    intro i _ e
    apply sum_eq_zero
    intro j _
    split
    · exact hu.1 i j k (by omega)
    · exact coeff_zero _)]
  rw [sum_eq_single_of_mem 0 (by simp) (by
    intro j _ e
    rw [if_neg (by omega),coeff_zero])]
  simpa using hu.2 k

/-- The analytic hypothesis for all derivative orders remains to be proved. -/
theorem conditional_obstruction (U : ℕ → ℕ → ℝ[X]) (bounds : LayerBounds U)
    (analytic_input : SmoothExpansion normalized (grouped U))
    (B : ℕ → ℝ[X]) (d : ℕ) (hB : B 0 ≠ 0) :
    ¬ Equation normalized B d := by
  apply obstruction analytic_input (lower_layers bounds) _ B d hB
  intro k
  rw [leading_log bounds]
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero k)

end P2143
end


/- Weak.lean -/

/-! An error class closed under differentiation. A sum of derivatives of
functions tending to zero cannot eventually dominate a positive constant. -/
noncomputable section
open Filter Polynomial Real Finset
open scoped Topology
namespace LogScale

def ErrorAt : ℕ → Fn → Prop
  | 0, f => Tendsto f atTop (𝓝 0)
  | n+1, f => ∃ g : Fn, Differentiable ℝ g ∧ ErrorAt n g ∧
      Tendsto (fun x => f x - deriv g x) atTop (𝓝 0)

variable {n m : ℕ} {f g : Fn}
lemma ErrorAt.liftOne (h : ErrorAt n f) : ErrorAt (n+1) f := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => 0, differentiable_const _, tendsto_const_nhds, ?_⟩
    simpa [ErrorAt] using h
  | succ n ih =>
    obtain ⟨g,d,e,k⟩ := h
    exact ⟨g,d,ih e,k⟩

lemma ErrorAt.lift (h : ErrorAt n f) (e : n ≤ m) : ErrorAt m f := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih.liftOne

lemma ErrorAt.add (h : ErrorAt n f) (k : ErrorAt n g) :
    ErrorAt n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero =>
    simp only [ErrorAt] at *
    simpa using h.add k
  | succ n ih =>
    obtain ⟨a,da,ha,ea⟩ := h
    obtain ⟨b,db,hb,eb⟩ := k
    refine ⟨_,da.add db,ih ha hb,?_⟩
    have e := ea.add eb
    rw [zero_add] at e
    apply e.congr
    intro x
    rw [deriv_add (da x) (db x)]
    ring

lemma ErrorAt.scale (h : ErrorAt n f) (c : ℝ) :
    ErrorAt n (fun x => c * f x) := by
  induction n generalizing f with
  | zero =>
    simp only [ErrorAt] at *
    simpa using h.const_mul c
  | succ n ih =>
    obtain ⟨a,da,ha,ea⟩ := h
    refine ⟨_,da.const_mul c,ih ha,?_⟩
    have e := ea.const_mul c
    rw [mul_zero] at e
    apply e.congr
    intro x
    rw [deriv_const_mul c (da x)]
    ring

lemma ErrorAt.not_positive (h : ErrorAt n f) (a : ℝ) (ha : 0 < a) :
    ¬ ∀ᶠ x in atTop, a ≤ f x := by
  induction n generalizing f a with
  | zero =>
    rw [ErrorAt] at h
    intro he
    obtain ⟨x,hx,hx'⟩ := (he.and (h.eventually (gt_mem_nhds ha))).exists
    exact hx.not_gt hx'
  | succ n ih =>
    obtain ⟨g,d,hg,e⟩ := h
    intro he
    have hhalf : 0 < a/2 := by linarith
    obtain ⟨A,hA⟩ := eventually_atTop.mp (he.and (e.eventually (gt_mem_nhds hhalf)))
    apply ih hg 1 zero_lt_one
    filter_upwards [eventually_ge_atTop (A + (1 - g A)/(a/2)),eventually_gt_atTop A] with y hy hy'
    obtain ⟨c,hc,ec⟩ := exists_deriv_eq_slope g hy' d.continuous.continuousOn d.differentiableOn
    obtain ⟨hc₁,hc₂⟩ := hA c hc.1.le
    have hb : a/2 ≤ (g y - g A)/(y-A) := by rw [← ec]; linarith
    have hl : (1-g A)/(a/2) ≤ y-A := by linarith
    have h1 := (div_le_iff₀ hhalf).mp hl
    have h2 := (le_div_iff₀ (sub_pos.mpr hy')).mp hb
    linarith

def Weak (f : Fn) := ∃ n, ErrorAt n f

lemma weak_of_limit (h : Tendsto f atTop (𝓝 0)) : Weak f := ⟨0,h⟩
lemma Weak.add (h : Weak f) (k : Weak g) : Weak (fun x => f x + g x) := by
  obtain ⟨n,a⟩ := h
  obtain ⟨m,b⟩ := k
  exact ⟨max n m, (a.lift (le_max_left n m)).add (b.lift (le_max_right n m))⟩
lemma Weak.scale (h : Weak f) (c : ℝ) : Weak (fun x => c * f x) := by
  obtain ⟨n,e⟩ := h
  exact ⟨n,e.scale c⟩
lemma Weak.neg (h : Weak f) : Weak (fun x => - f x) := by simpa using h.scale (-1)
lemma Weak.diff (h : Weak f) (d : Differentiable ℝ f) : Weak (deriv f) := by
  obtain ⟨n,e⟩ := h
  exact ⟨n+1,f,d,e,by simp⟩
lemma Weak.not_positive (h : Weak f) (a : ℝ) (ha : 0 < a) :
    ¬ ∀ᶠ x in atTop, a ≤ f x := h.choose_spec.not_positive a ha

lemma Weak.down (h : Weak f) : Weak (fun x => f x / exp x) := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing f with
  | zero =>
    rw [ErrorAt] at hn
    exact weak_of_limit (hn.div_atTop tendsto_exp_atTop)
  | succ n ih =>
    obtain ⟨g,d,hg,e⟩ := hn
    have w := ih hg
    have v := w.diff (d.div Real.differentiable_exp exp_ne_zero)
    have b := (v.add w).add (weak_of_limit (e.div_atTop tendsto_exp_atTop))
    convert! b using 1
    funext x
    rw [show deriv (fun x => g x / exp x) x = _ from
      (((d x).hasDerivAt).div (Real.hasDerivAt_exp x) (exp_ne_zero x)).deriv]
    field_simp
    ring

lemma Weak.poly_zero (p : ℝ[X]) (h : Weak (fun x : ℝ => p.eval x)) : p = 0 := by
  by_cases e : 0 < p.degree
  · rcases le_total 0 p.leadingCoeff with l|l
    · exact (h.not_positive 1 zero_lt_one
        ((p.tendsto_atTop_of_leadingCoeff_nonneg e l).eventually (eventually_ge_atTop 1))).elim
    · apply False.elim
      apply h.neg.not_positive 1 zero_lt_one
      filter_upwards [(p.tendsto_atBot_of_leadingCoeff_nonpos e l).eventually
          (eventually_le_atBot (-1))] with x hx
      linarith
  · have a := eq_C_of_degree_le_zero (not_lt.mp e)
    rw [a] at h ⊢
    simp only [eval_C] at h
    rcases lt_trichotomy 0 (p.coeff 0) with l|l|l
    · exact (h.not_positive _ l (Eventually.of_forall fun _ => le_rfl)).elim
    · rw [← l,map_zero]
    · exact (h.neg.not_positive _ (neg_pos.mpr l) (Eventually.of_forall fun _ => le_rfl)).elim

end LogScale
end


/- WeakRows.lean -/

/-! Weak expansions use the very same remainders as Expansion.
The derivative rule below makes no estimate on the derivative of a little-o. -/
noncomputable section
open Filter Polynomial Real Finset
open scoped Topology
namespace LogScale

def WeakRows (f : Fn) (P : Row) : Prop := ∀ n, Weak (remainder f P n)
variable {f g : Fn} {P Q : Row}

lemma Expansion.weak (h : Expansion f P) : WeakRows f P :=
  fun n => weak_of_limit (h n)

lemma WeakRows.add (h : WeakRows f P) (k : WeakRows g Q) :
    WeakRows (fun x => f x + g x) (fun n => P n + Q n) := by
  intro n
  have e : remainder (fun x => f x + g x) (fun n => P n + Q n) n =
      fun x => remainder f P n x + remainder g Q n x := by
    induction n with
    | zero => funext; simp [remainder]; ring
    | succ n ih => funext; simp only [remainder,ih,eval_add]; ring
  rw [e]
  exact (h n).add (k n)

lemma WeakRows.const_mul (h : WeakRows f P) (c : ℝ) :
    WeakRows (fun x => c * f x) (fun n => C c * P n) := by
  intro n
  have e : remainder (fun x => c * f x) (fun n => C c * P n) n =
      fun x => c * remainder f P n x := by
    induction n with
    | zero => funext; simp [remainder]; ring
    | succ n ih => funext; simp only [remainder,ih,eval_mul,eval_C]; ring
  rw [e]
  exact (h n).scale c

lemma zeroRows : WeakRows (fun _ => 0) (fun _ => 0) := expand_zero.weak

lemma sumRows {ι : Type} (S : Finset ι) (F : ι → Fn) (A : ι → Row)
    (h : ∀ i, WeakRows (F i) (A i)) :
    WeakRows (fun x => ∑ i ∈ S, F i x) (fun n => ∑ i ∈ S, A i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zeroRows
  | @insert a S ha ih => simp only [sum_insert ha]; exact (h a).add ih

lemma WeakRows.down (h : WeakRows f P) :
    WeakRows (fun x => f x / exp x) (shift P 1) := by
  have b : remainder (fun x => f x / exp x) (shift P 1) 0 = fun x => f x / exp x := by
    simp [remainder,shift]
  intro n
  cases n with
  | zero =>
    rw [b]
    have z := (h 0).down.add (weak_of_limit (P 0).tendsto_div_exp_atTop)
    convert! z using 1
    funext x; simp only [remainder]; ring
  | succ n =>
    have e : remainder (fun x => f x / exp x) (shift P 1) (n+1) = remainder f P n := by
      induction n with
      | zero =>
        funext x
        simp [shift,remainder]
        field_simp
      | succ n ih =>
        funext x
        rw [remainder,ih]
        simp [remainder,shift]
    rw [e]
    exact h n

lemma WeakRows.divide (h : WeakRows f P) (j : ℕ) :
    WeakRows (fun x => f x / exp x ^ j) (shift P j) := by
  induction j with
  | zero => simpa [shift,show shift P 0 = P by funext n; simp [shift]] using h
  | succ j ih =>
    have eq : shift (shift P j) 1 = shift P (j+1) := by
      funext n
      unfold shift
      split_ifs <;> first | rfl | omega | congr 1; omega
    have he : (fun x => f x / exp x ^ (j+1)) = fun x => f x / exp x ^ j / exp x := by
      funext x; rw [pow_succ]; ring
    rw [he,← eq]
    exact ih.down


lemma WeakRows.vanish (h : WeakRows f P) (hz : ∀ x, f x = 0) (n : ℕ) : P n = 0 := by
  have hr (m : ℕ) : P m = 0 ∧ ∀ x, remainder f P m x = 0 := by
    induction m with
    | zero =>
      have a : Weak (fun x : ℝ => (P 0).eval x) := by
        simpa only [remainder,hz,zero_sub,neg_neg] using (h 0).neg
      have e := a.poly_zero
      exact ⟨e,by simp [remainder,e,hz]⟩
    | succ m ih =>
      have a : Weak (fun x : ℝ => (P (m+1)).eval x) := by
        simpa only [remainder,ih.2,mul_zero,zero_sub,neg_neg] using (h (m+1)).neg
      have e := a.poly_zero
      exact ⟨e,by simp [remainder,e,ih.2]⟩
  exact (hr n).1

lemma rem_diff (df : Differentiable ℝ f) (P : Row) (n : ℕ) :
    Differentiable ℝ (remainder f P n) := by
  induction n with
  | zero => exact df.sub (fun x => ((P 0).hasDerivAt x).differentiableAt)
  | succ n ih =>
    exact (Real.differentiable_exp.mul ih).sub (fun x => ((P (n+1)).hasDerivAt x).differentiableAt)

def nextRow (P : Row) : Row := fun n => derivative (P n) - C (n:ℝ) * P n

lemma rem_deriv (df : Differentiable ℝ f) (P : Row) (n : ℕ) (x : ℝ) :
    remainder (deriv f) (nextRow P) n x =
    deriv (remainder f P n) x - n * remainder f P n x := by
  induction n with
  | zero =>
    have e := ((df x).hasDerivAt.sub ((P 0).hasDerivAt x)).deriv
    rw [show deriv (remainder f P 0) x = _ from e]
    simp [remainder,nextRow]
  | succ n ih =>
    have e := (((hasDerivAt_exp x).mul ((rem_diff df P n x).hasDerivAt)).sub
      ((P (n+1)).hasDerivAt x)).deriv
    rw [show deriv (remainder f P (n+1)) x = _ from e]
    simp only [remainder,ih,nextRow,eval_sub,eval_mul,eval_C,Nat.cast_add,Nat.cast_one]
    ring

lemma WeakRows.diff (h : WeakRows f P) (df : Differentiable ℝ f) :
    WeakRows (deriv f) (nextRow P) := by
  intro n
  have e := ((h n).diff (rem_diff df P n)).add ((h n).scale (-(n:ℝ)))
  convert! e using 1
  funext x
  rw [rem_deriv df]; ring

lemma WeakRows.all_jets (h : WeakRows f P) (df : ∀ i, Differentiable ℝ (iteratedDeriv i f))
    (i : ℕ) : WeakRows (iteratedDeriv i f) (jet P i) := by
  induction i with
  | zero => simpa [jet] using h
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact ih.diff (df i)

end LogScale
end


/- Independence.lean -/

/-! No exponential-polynomial differential equation, assuming only an
undifferentiated expansion with successive record log degrees. -/
noncomputable section
open Filter Polynomial Real Finset
namespace LogScale

def twisted (M : ℕ) (q : ℝ[X]) (P : Row) : Row := fun n =>
  ∑ j ∈ range (M+1), C (q.coeff j) * shift P (M-j) n

lemma WeakRows.poly {f : Fn} {P : Row} (h : WeakRows f P) (q : ℝ[X]) (M : ℕ)
    (hq : q.natDegree ≤ M) :
    WeakRows (fun x => q.eval (exp x) * f x / exp x ^ M) (twisted M q P) := by
  have he := sumRows (range (M+1)) (fun j x => q.coeff j * (f x / exp x ^ (M-j)))
    (fun j n => C (q.coeff j) * shift P (M-j) n)
    (fun j => (h.divide (M-j)).const_mul (q.coeff j))
  convert! he using 1
  funext x
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq),sum_mul,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [pow_sub₀ _ (exp_ne_zero x) hle]
  field_simp

def Staircase (P : Row) : Prop :=
  (∀ n k, n < 2*k → (P n).coeff k = 0) ∧ ∀ k, (P (2*k)).coeff k ≠ 0

lemma Staircase.coeff {P : Row} (h : Staircase P) (M : ℕ) (q : ℝ[X]) (i k : ℕ) :
    (twisted M q (jet P i) (2*k)).coeff k =
      q.coeff M * ((-(↑(2*k):ℝ))^i * (P (2*k)).coeff k) := by
  unfold twisted
  rw [finsetSum_coeff, sum_eq_single_of_mem M (mem_range.mpr (by omega)) (by
    intro j hj e
    rw [mem_range] at hj
    rw [coeff_C_mul,shift]
    split
    · rw [jet_coeff _ _ _ _ (fun l hl => h.1 _ l (by omega)),
        h.1 _ k (by omega),mul_zero,mul_zero]
    · simp)]
  rw [coeff_C_mul, shift, Nat.sub_self,if_pos (by omega),Nat.sub_zero,
      jet_coeff _ _ _ _ (fun l hl => h.1 _ l (by omega))]

def Independent (v : ℕ → Fn) : Prop :=
  ∀ (d : ℕ) (q : ℕ → ℝ[X]), (∀ x, ∑ i ∈ range (d+1), (q i).eval (exp x) * v i x = 0) →
    ∀ i ≤ d, q i = 0

lemma roots {d : ℕ} (a : ℕ → ℝ)
    (h : ∀ k : ℕ, ∑ i ∈ range (d+1), a i * (-(↑(2*k) : ℝ))^i = 0) :
    ∀ i ≤ d, a i = 0 := by
  let p : ℝ[X] := ∑ i ∈ range (d+1), C (a i) * X^i
  have hp : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun k : ℕ => -((↑(2*k) : ℝ))) := by
      intro i j e
      have eq : 2*i = 2*j := by exact_mod_cast neg_injective e
      omega
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨k,rfl⟩
    simp only [p,Set.mem_ofPred_eq,eval_zero,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
    exact h k
  intro i hi
  have e : p.coeff i = a i := by
    simp [p,finsetSum_coeff,coeff_C_mul,coeff_X_pow,show i < d+1 by omega]
  rw [← e,hp,coeff_zero]

theorem independent {f : Fn} {P : Row}
    (hf : Expansion f P) (df : ∀ i, Differentiable ℝ (iteratedDeriv i f))
    (hp : Staircase P) : Independent (fun i => iteratedDeriv i f) := by
  intro d q eq i ile
  by_contra bad
  let s := (range (d+1)).filter (fun j => q j ≠ 0)
  have hne : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩⟩
  obtain ⟨a,ha,hm⟩ := s.exists_max_image (fun j => (q j).natDegree) hne
  let M := (q a).natDegree
  have le (j : ℕ) (hj : j ∈ range (d+1)) : (q j).natDegree ≤ M := by
    by_cases e : q j = 0
    · simp [e]
    exact hm j (mem_filter.mpr ⟨hj,e⟩)
  let b := fun j => (q j).coeff M
  have zeros (k : ℕ) : ∑ j ∈ range (d+1), b j * (-(↑(2*k) : ℝ))^j = 0 := by
    have ex : WeakRows (fun x => ∑ j ∈ range (d+1),
        (q j).eval (exp x) * iteratedDeriv j f x / exp x ^ M)
        (fun n => ∑ j ∈ range (d+1), twisted M (q j) (jet P j) n) := by
      suffices aux : ∀ t : Finset ℕ, t ⊆ range (d+1) →
          WeakRows (fun x => ∑ j ∈ t, (q j).eval (exp x) * iteratedDeriv j f x / exp x ^ M)
            (fun n => ∑ j ∈ t, twisted M (q j) (jet P j) n) from aux _ (Subset.refl _)
      intro t
      induction t using Finset.induction_on with
      | empty => intro; simpa using zeroRows
      | @insert j t hj ih =>
        intro ht
        simp only [sum_insert hj]
        exact ((hf.weak.all_jets df j).poly _ M (le j (ht (mem_insert_self j t)))).add
          (ih (Subset.trans (subset_insert _ _) ht))
    have e := ex.vanish (fun x => by simp only [div_eq_mul_inv, ← sum_mul,eq,zero_mul]) (2*k)
    have ec := congrArg (fun z : ℝ[X] => z.coeff k) e
    simp only [finsetSum_coeff, hp.coeff, coeff_zero] at ec
    apply (mul_eq_zero.mp (show (∑ j ∈ range (d+1), b j * (-(↑(2*k) : ℝ))^j) *
        (P (2*k)).coeff k = 0 from by
      rw [sum_mul]; simpa only [b,mul_assoc] using ec)).resolve_right (hp.2 k)
  have hb := roots b zeros a (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1))
  exact (mem_filter.mp ha).2 (leadingCoeff_eq_zero.mp hb)

end LogScale
end


/- Triangular.lean -/

/-! A triangular change of differential operators with coefficients in R[exp x]. -/
noncomputable section
open Polynomial Real Finset
namespace LogScale

def Low (v : ℕ → Fn) (n : ℕ) (f : Fn) : Prop :=
  ∃ q : ℕ → ℝ[X], ∀ x, f x = ∑ i ∈ range n, (q i).eval (exp x) * v i x

variable {v : ℕ → Fn} {m n : ℕ} {f g : Fn}

lemma low_zero : Low v n (fun _ => 0) := ⟨fun _ => 0, by simp⟩

lemma low_basis (h : m < n) : Low v n (v m) := by
  refine ⟨fun i => if i = m then 1 else 0, ?_⟩
  intro x
  rw [sum_eq_single_of_mem m (mem_range.mpr h) (by
    intro j _ hj
    simp [hj])]
  simp

lemma Low.add (a : Low v n f) (b : Low v n g) : Low v n (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨fun i => p i + q i,by simp only [hp,hq,eval_add,add_mul,sum_add_distrib,forall_const]⟩

lemma Low.scale (h : Low v n f) (p : ℝ[X]) :
    Low v n (fun x => p.eval (exp x) * f x) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨fun i => p*q i,by simp only [hq,eval_mul,mul_sum,mul_assoc,forall_const]⟩

lemma low_sum (s : Finset ℕ) (F : ℕ → Fn) (h : ∀ i ∈ s, Low v n (F i)) :
    Low v n (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (low_zero (v := v) (n := n))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Low.mono (h : Low v n f) (le : n ≤ m) : Low v m f := by
  obtain ⟨q,rfl'⟩ := h
  rw [funext rfl']
  exact low_sum _ (fun i x => (q i).eval (exp x) * v i x)
    (fun i hi => (low_basis ((mem_range.mp hi).trans_le le)).scale (q i))

def ChainDeriv (v : ℕ → Fn) := ∀ i x, HasDerivAt (v i) (v (i+1) x) x

lemma Low.diff (h : Low v n f) (dv : ChainDeriv v) :
    Differentiable ℝ f ∧ Low v (n+1) (deriv f) := by
  obtain ⟨q,hq⟩ := h
  let F : ℕ → Fn := fun i x => (q i).eval (exp x) * v i x
  let G : ℕ → Fn := fun i x =>
    ((q i).derivative * X).eval (exp x) * v i x + (q i).eval (exp x) * v (i+1) x
  have hd (x : ℝ) : HasDerivAt f (∑ i ∈ range n, G i x) x := by
    rw [show f = fun x => ∑ i ∈ range n, F i x from funext hq]
    apply HasDerivAt.fun_sum (A := F) (A' := fun i => G i x)
    intro i _
    simpa only [F,G,eval_mul,eval_X,Function.comp_def] using!
      ((((q i).hasDerivAt (exp x)).comp x (hasDerivAt_exp x)).mul (dv i x))
  refine ⟨fun x => (hd x).differentiableAt,?_⟩
  rw [show deriv f = _ from funext fun x => (hd x).deriv]
  apply low_sum
  intro i hi
  rw [mem_range] at hi
  exact ((low_basis (v := v) (show i < n+1 by omega)).scale ((q i).derivative * X)).add
    ((low_basis (show i+1 < n+1 by omega)).scale (q i))

lemma Independent.top (h : Independent v) (hf : Low v n f) (p : ℝ[X])
    (he : ∀ x, f x + p.eval (exp x) * v n x = 0) : p = 0 := by
  obtain ⟨q,hq⟩ := hf
  let a := fun i => if i = n then p else q i
  suffices eq : ∀ x, ∑ i ∈ range (n+1), (a i).eval (exp x) * v i x = 0 by
    simpa [a] using h n a eq n le_rfl
  intro x
  rw [sum_range_succ,show a n = p by simp [a],← he x,hq]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [a,(mem_range.mp hi).ne]

/-- A first-order recurrence with unit derivative coefficient changes each
order by a linear combination of strictly lower orders. -/
theorem triangular {w : ℕ → Fn} (dv : ChainDeriv v) (h0 : w 0 = v 0)
    (p : ℕ → ℝ[X]) (hrec : ∀ n x, w (n+1) x = deriv (w n) x + (p n).eval (exp x) * w n x)
    (n : ℕ) : ∃ g, Low v n g ∧ ∀ x, w n x = v n x + g x := by
  induction n with
  | zero => exact ⟨_,low_zero,by simp [h0]⟩
  | succ n ih =>
    obtain ⟨g,hg,e⟩ := ih
    obtain ⟨dg,hg'⟩ := hg.diff dv
    have hw : Low v (n+1) (w n) := by
      rw [funext e]
      exact (low_basis (Nat.lt_succ_self n)).add (hg.mono (by omega))
    refine ⟨_,hg'.add (hw.scale (p n)),?_⟩
    intro x
    have hd : deriv (w n) x = v (n+1) x + deriv g x := by
      rw [funext e]
      exact ((dv n x).add (dg x).hasDerivAt).deriv
    rw [hrec,hd,add_assoc]

theorem Independent.transform (h : Independent v) {w : ℕ → Fn} (dv : ChainDeriv v)
    (h0 : w 0 = v 0) (p : ℕ → ℝ[X])
    (hrec : ∀ n x, w (n+1) x = deriv (w n) x + (p n).eval (exp x) * w n x) :
    Independent w := by
  intro d q eq
  induction d with
  | zero =>
    intro i hi
    have := Nat.eq_zero_of_le_zero hi
    subst i
    apply h.top (n := 0) low_zero
    intro x
    simpa [h0] using eq x
  | succ d ih =>
    obtain ⟨g,hg,e⟩ := triangular dv h0 p hrec (d+1)
    have low : Low v (d+1) (fun x => ∑ i ∈ range (d+1), (q i).eval (exp x) * w i x) := by
      apply low_sum _ (fun i x => (q i).eval (exp x) * w i x)
      intro i hi
      obtain ⟨b,hb,eb⟩ := triangular dv h0 p hrec i
      rw [mem_range] at hi
      have hw : Low v (d+1) (w i) := by
        rw [funext eb]
        exact (low_basis hi).add (hb.mono hi.le)
      exact hw.scale _
    have last : q (d+1) = 0 := by
      apply h.top (low.add (hg.scale (q (d+1))))
      intro x
      have hx := eq x
      rw [sum_range_succ,e,mul_add] at hx
      rw [add_assoc, add_comm ((q (d+1)).eval (exp x) * g x)]
      exact hx
    intro i hi
    rcases hi.eq_or_lt with a|a
    · rwa [a]
    · apply ih _ _ (by omega)
      intro x
      simpa only [sum_range_succ _ (d+1),last,eval_zero,zero_mul,add_zero] using eq x
end LogScale
end


/- Gauge.lean -/

/-! Pullback along z = -exp(2 x), and removal of the exponential factor.
The elementary terms removed in the manuscript are beyond every order. -/
noncomputable section
open Polynomial Real Filter Finset
open scoped Topology ContDiff
namespace LogScale

def point (x : ℝ) := -(exp x)^2
def speed (x : ℝ) := -2 * exp x ^ 2
def factor (x : ℝ) := exp x ^ 4 * exp (-(exp x ^ 6)/6)
def scaled (v : ℕ → Fn) (n : ℕ) (x : ℝ) :=
  speed x ^ n * factor x * v n (point x)
def correction (n : ℕ) : ℝ[X] := (X : ℝ[X])^6 - C (4 + 2*(n:ℝ))

lemma point_d (x : ℝ) : HasDerivAt point (speed x) x := by
  convert! ((hasDerivAt_exp x).fun_pow 2).neg using 1
  simp [speed]; ring

lemma speed_d (x : ℝ) : HasDerivAt speed (2 * speed x) x := by
  convert! ((hasDerivAt_exp x).fun_pow 2).const_mul (-2) using 1
  simp [speed]; ring

lemma speed_pow (x : ℝ) (n : ℕ) :
    HasDerivAt (fun y => speed y ^ n) (2 * n * speed x ^ n) x := by
  induction n with
  | zero => simpa using (hasDerivAt_const x (1:ℝ))
  | succ n ih =>
    simp only [pow_succ]
    convert! ih.fun_mul (speed_d x) using 1
    push_cast; ring

lemma factor_d (x : ℝ) : HasDerivAt factor ((4 - exp x ^ 6) * factor x) x := by
  convert! ((hasDerivAt_exp x).fun_pow 4).fun_mul
    ((((hasDerivAt_exp x).fun_pow 6).neg.div_const 6).exp) using 1
  norm_num [factor]; ring

lemma scaled_step {v : ℕ → Fn} (dv : ChainDeriv v) (n : ℕ) (x : ℝ) :
    scaled v (n+1) x = deriv (scaled v n) x +
      (correction n).eval (exp x) * scaled v n x := by
  have h := (((speed_pow x n).fun_mul (factor_d x)).fun_mul
    ((dv n (point x)).comp x (point_d x))).deriv
  rw [show deriv (scaled v n) x = _ from h]
  simp only [scaled,correction,eval_sub,eval_pow,eval_X,eval_C,Function.comp_apply,pow_succ (speed x) n]
  ring

def negligible (x : ℝ) := factor x * (1 + exp x ^ 2)

lemma exp_tail (n : ℕ) :
    Tendsto (fun x => exp x ^ n * negligible x) atTop (𝓝 0) := by
  let p : ℝ[X] := X^n * (X^4 * (1 + X^2))
  have hu := p.tendsto_div_exp_atTop.comp Real.tendsto_exp_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with x
    unfold negligible factor; positivity
  · filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop 6)] with x hx
    have hl : exp x ≤ exp x ^ 6 / 6 := by
      have a := pow_le_pow_right₀ (show 1 ≤ exp x by linarith) (show 2 ≤ (6:ℕ) by decide)
      nlinarith [exp_pos x]
    simp only [Function.comp_apply,p,eval_mul,eval_X,eval_pow,eval_add,eval_one,
      negligible,factor,neg_div,exp_neg]
    rw [show exp x ^ n * (exp x ^ 4 * (exp (exp x ^ 6 / 6))⁻¹ * (1 + exp x ^ 2)) =
        exp x ^ n * (exp x ^ 4 * (1 + exp x ^ 2)) / exp (exp x ^ 6 / 6) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) (exp_le_exp.mpr hl)

lemma negligible_expansion : Expansion negligible (fun _ => 0) := by
  intro n
  have e : remainder negligible (fun _ => 0) n = fun x => exp x ^ n * negligible x := by
    induction n with
    | zero => simp [remainder]
    | succ n ih => funext x; simp [remainder,ih]; ring
  rw [e]
  exact exp_tail n

def realJet (y : ℂ → ℂ) (i : ℕ) (x : ℝ) := (iteratedDeriv i y (x:ℂ)).re

lemma all_diff {y : ℂ → ℂ} (dy : Differentiable ℂ y) (i : ℕ) :
    Differentiable ℂ (iteratedDeriv i y) := by
  induction i with
  | zero => simpa
  | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma chain_realJet {y : ℂ → ℂ} (dy : Differentiable ℂ y) : ChainDeriv (realJet y) := by
  intro i x
  unfold realJet
  rw [iteratedDeriv_succ]
  exact ((all_diff dy i x).hasDerivAt).real_of_complex

lemma smooth_scaled {y : ℂ → ℂ} (dy : Differentiable ℂ y) :
    ContDiff ℝ ∞ (scaled (realJet y) 0) := by
  have hc : ContDiff ℝ ∞ y := (dy.contDiff (n := ∞)).restrict_scalars ℝ
  unfold scaled realJet point factor speed
  simp only [iteratedDeriv_zero,pow_zero,one_mul]
  refine ContDiff.mul (by fun_prop) ?_
  exact Complex.reCLM.contDiff.comp (hc.comp (Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => -(exp x)^2) by fun_prop)))

theorem scaled_independent {y : ℂ → ℂ} (dy : Differentiable ℂ y)
    {P : Row} (h : Expansion (scaled (realJet y) 0) P) (hp : Staircase P) :
    Independent (scaled (realJet y)) := by
  have df := fun i => (smooth_scaled dy).differentiable_iteratedDeriv i (by norm_cast; exact WithTop.coe_lt_top _)
  have chain : ChainDeriv (fun i => iteratedDeriv i (scaled (realJet y) 0)) := by
    intro i x
    dsimp only
    rw [iteratedDeriv_succ]
    exact (df i x).hasDerivAt
  exact (independent h df hp).transform chain (by simp) correction (scaled_step (chain_realJet dy))

end LogScale

namespace P2143
open LogScale

lemma restore {P : Row} (h : Expansion normalized P) :
    Expansion (scaled (realJet (omegaFun 0)) 0) P := by
  have e : scaled (realJet (omegaFun 0)) 0 = fun x => normalized x + negligible x := by
    funext x
    have h2 : exp (2*x) = exp x ^ 2 := by rw [two_mul,exp_add,sq]
    simp only [scaled,realJet,iteratedDeriv_zero,point,factor,pow_zero,one_mul,
      normalized,negligible,h2,Complex.ofReal_neg,← pow_mul]
    norm_num; ring
  rw [e]
  simpa using h.add negligible_expansion
end P2143
end


/- Holonomic.lean -/

/-! D-finiteness here is local at 0. Both the independent variable and
the polynomial coefficients are complex. No global ODE is assumed. -/
noncomputable section
open Finset Polynomial Filter Real
open scoped Topology ComplexConjugate
namespace LogScale

def operatorVal (y : ℂ → ℂ) (d : ℕ) (p : ℕ → ℂ[X]) (z : ℂ) :=
  ∑ i ∈ range (d+1), (p i).eval z * iteratedDeriv i y z

def DFiniteAtZero (y : ℂ → ℂ) : Prop :=
  ∃ (d : ℕ) (p : ℕ → ℂ[X]), p d ≠ 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), operatorVal y d p z = 0

variable {y : ℂ → ℂ}

lemma global_ode (dy : Differentiable ℂ y) {d : ℕ} {p : ℕ → ℂ[X]}
    (h : ∀ᶠ z in 𝓝 (0:ℂ), operatorVal y d p z = 0) (z : ℂ) : operatorVal y d p z = 0 := by
  have he : Differentiable ℂ (operatorVal y d p) :=
    Differentiable.fun_sum fun i _ => (p i).differentiable.mul (all_diff dy i)
  have a : AnalyticOnNhd ℂ (operatorVal y d p) Set.univ := fun x _ => he.analyticAt x
  have b : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) Set.univ := fun _ _ => analyticAt_const
  exact a.eqOn_of_preconnected_of_eventuallyEq b isPreconnected_univ
    (Set.mem_univ (0:ℂ)) h (Set.mem_univ z)

def RealAxis (y : ℂ → ℂ) := ∀ x : ℝ, ((y x).re : ℂ) = y x

lemma real_jet_eq (dy : Differentiable ℂ y) (hy : RealAxis y) (n : ℕ) (x : ℝ) :
    (realJet y n x : ℂ) = iteratedDeriv n y (x : ℂ) := by
  induction n generalizing x with
  | zero => simpa [realJet] using hy x
  | succ n ih =>
    have a := (chain_realJet dy n x).ofReal_comp
    rw [funext ih] at a
    rw [iteratedDeriv_succ]
    exact a.unique ((all_diff dy n (x:ℂ)).hasDerivAt.comp_ofReal)

def projection (q : ℂ[X]) (c : ℂ) : ℝ[X] :=
  ∑ i ∈ range (q.natDegree+1), C (c*q.coeff i).re * (-(X : ℝ[X])^2)^i

lemma projection_eval (q : ℂ[X]) (c : ℂ) (x : ℝ) :
    (projection q c).eval x = (c * q.eval (↑(-(x^2) : ℝ))).re := by
  rw [eval_eq_sum_range (p := q),Finset.mul_sum,Complex.re_sum,projection,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← Complex.ofReal_pow,Complex.mul_re (c * q.coeff i),Complex.ofReal_re,Complex.ofReal_im]
  simp

lemma projection_faithful (q : ℂ[X]) (h : ∀ c, projection q c = 0) : q = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  let z : ℕ → ℂ := fun k => ↑(-((k:ℝ)^2))
  have inj : Function.Injective z := by
    intro i j e
    have e' : (i:ℝ)^2 = (j:ℝ)^2 := neg_injective (Complex.ofReal_injective e)
    have ei : (i:ℝ) = (j:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
    exact_mod_cast ei
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨k,rfl⟩
  simp only [Set.mem_ofPred_eq,eval_zero]
  let c := conj (q.eval (z k))
  have a := projection_eval q c k
  change (projection q c).eval (k:ℝ) = (c * q.eval (z k)).re at a
  unfold c at a
  rw [h _,eval_zero,mul_comm,Complex.mul_conj,Complex.ofReal_re] at a
  exact Complex.normSq_eq_zero.mp a.symm

def substPoly (p : ℕ → ℂ[X]) (c : ℂ) (d i : ℕ) : ℝ[X] :=
  projection (p i) c * (C (-2) * (X : ℝ[X])^2)^(d-i)

lemma scaled_relation (dy : Differentiable ℂ y) (hy : RealAxis y) (d : ℕ) (p : ℕ → ℂ[X])
    (eq : ∀ z, operatorVal y d p z = 0) (c : ℂ) (x : ℝ) :
    ∑ i ∈ range (d+1), (substPoly p c d i).eval (exp x) * scaled (realJet y) i x = 0 := by
  have e := congrArg (fun a : ℂ => (c*a).re) (eq (point x))
  simp only [operatorVal,Finset.mul_sum,Complex.re_sum,mul_zero,Complex.zero_re] at e
  calc
    _ = (∑ i ∈ range (d+1), (c * ((p i).eval (↑(point x) : ℂ) * iteratedDeriv i y (point x))).re)
        * (speed x ^ d * factor x) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have hle := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [substPoly,eval_mul,projection_eval,eval_pow,eval_mul,eval_C,eval_pow,eval_X,scaled,
        ← real_jet_eq dy hy,← mul_assoc c,Complex.mul_re (c * _),Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero]
      have a : speed x ^ (d-i) * speed x ^ i = speed x ^ d := by
        rw [← pow_add,Nat.sub_add_cancel hle]
      rw [← a]
      unfold speed point; ring
    _ = 0 := by rw [e,zero_mul]

theorem not_dfinite (dy : Differentiable ℂ y) (hy : RealAxis y)
    {P : Row} (h : Expansion (scaled (realJet y) 0) P) (hp : Staircase P) :
    ¬ DFiniteAtZero y := by
  rintro ⟨d,p,hd,e⟩
  apply hd
  apply projection_faithful
  intro c
  have a := scaled_independent dy h hp d (substPoly p c d)
    (scaled_relation dy hy d p (global_ode dy e) c) d le_rfl
  simpa [substPoly] using a

end LogScale
end


/- Reduction.lean -/

/-! The remaining hypotheses concern only values on the negative real axis. -/
noncomputable section
open Filter Polynomial Real LogScale
open scoped ComplexConjugate
namespace P2143

lemma R_real (w : Pattern.Word) (n : ℕ) : conj (R (-1) w n) = R (-1) w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => simp [R]
    | m+4 =>
      rw [R,map_mul,map_add,map_add,ih (m+2) (by omega),ih (m+1) (by omega)]
      simp [act,apply_ite (conj : ℂ →+* ℂ)]

lemma omega_real : RealAxis (omegaFun 0) := by
  intro x
  apply Complex.conj_eq_iff_re.mp
  rw [omega_formula,map_sub,map_sub,Complex.conj_tsum]
  simp [piece,clusters,PowerSeries.coeff_mk,avg,Pattern.mean,map_sum,R_real]

/-- The real-axis expansion alone suffices. The putative differential
equation may have arbitrary complex polynomial coefficients. -/
theorem not_dfinite_of_expansion {P : Row} (h : Expansion normalized P) (hp : Staircase P) :
    ¬ DFiniteAtZero (omegaFun 0) :=
  not_dfinite (entire 0) omega_real (restore h) hp

theorem not_dfinite_of_layers (U : ℕ → ℕ → ℝ[X]) (bounds : LayerBounds U)
    (analytic_input : Expansion normalized (grouped U)) :
    ¬ DFiniteAtZero (omegaFun 0) := by
  apply not_dfinite_of_expansion analytic_input
  refine ⟨lower_layers bounds,?_⟩
  intro k
  rw [leading_log bounds]
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero k)

end P2143
end


/- Resum.lean -/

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
end


/- Phase.lean -/

/-! Quantitative real-axis Laplace bounds. We deliberately use a larger
constant than the sharp leading coefficient of the pair integral. -/
noncomputable section
open Real Set MeasureTheory intervalIntegral
namespace P2143.Laplace

def phase (u : ℝ) : ℝ := u^2/2 - u^3/3
def density (u : ℝ) := u*(1-u)
def weight (s u : ℝ) := u * exp (-s * phase u)
def K (s u v : ℝ) := exp (-s * (phase v - phase u))

@[fun_prop] lemma phase_cont : Continuous phase := by unfold phase; fun_prop
@[fun_prop] lemma weight_cont (s) : Continuous (weight s) := by unfold weight; fun_prop
@[fun_prop] lemma K_cont (s u) : Continuous (K s u) := by unfold K; fun_prop

lemma endpoint {s : ℝ} (hs : 0 < s) :
    (∫ u in (0:ℝ)..1, weight s u) ≤ 3/s := by
  let g := fun u : ℝ => u * exp (-s * u^2 / 6)
  have a : (∫ u in (0:ℝ)..1, weight s u) ≤ ∫ u in (0:ℝ)..1, g u := by
    apply integral_mono_on zero_le_one ((weight_cont s).intervalIntegrable _ _)
      ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)
    intro u hu
    have le : u^2/6 ≤ phase u := by
      unfold phase
      nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu.2)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left le hs.le])) hu.1
  refine a.trans ?_
  let G := fun u : ℝ => -(3/s) * exp (-s * u^2 / 6)
  have hd (u : ℝ) : HasDerivAt G (g u) u := by
    convert! (((((hasDerivAt_id' u).fun_pow 2).const_mul (-s)).div_const 6).exp).const_mul
      (-(3/s)) using 1
    norm_num [g]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (f := G) (fun u _ => hd u)
    ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)]
  have G0 : G 0 = -(3/s) := by simp [G]
  have G1 : G 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (exp_pos _).le
  rw [G0]; linarith

lemma phase_gap {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    density u * (v-u)/2 ≤ phase v - phase u ∧ (v-u)^2/6 ≤ phase v - phase u := by
  have a := sub_nonneg.mpr hv
  have b := sub_nonneg.mpr huv
  have h := mul_nonneg (mul_nonneg hu a) b
  have h1 := mul_nonneg hu (sq_nonneg (v-u))
  have h2 := mul_nonneg a (sq_nonneg (v-u))
  have h3 := pow_nonneg b 3
  unfold density phase
  constructor <;> nlinarith

lemma line_bound {s δ u v : ℝ} (hs : 0 < s) (he : s * δ^2 = 1)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    K s u v ≤ exp 1 * exp (-(s * (density u + δ) / 12) * (v-u)) := by
  obtain ⟨a,b⟩ := phase_gap hu hv huv
  have e : (density u + δ)*(v-u) ≤ 12 * (phase v - phase u) + δ^2 := by
    nlinarith [sq_nonneg (δ-(v-u)),sq_nonneg δ,sq_nonneg (v-u)]
  rw [K,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left e hs.le]

lemma linear_integral {t u : ℝ} (ht : 0 < t) :
    (∫ v in u..1, exp (-t*(v-u))) ≤ 1/t := by
  let F := fun v : ℝ => -(1/t) * exp (-t*(v-u))
  have d (v : ℝ) : HasDerivAt F (exp (-t*(v-u))) v := by
    convert! ((((hasDerivAt_id' v).sub_const u).const_mul (-t)).exp).const_mul (-(1/t)) using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (f := F) (fun v _ => d v)
    ((show Continuous fun v => exp (-t*(v-u)) by fun_prop).intervalIntegrable _ _)]
  have F0 : F u = -(1/t) := by simp [F]
  have F1 : F 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (exp_pos _).le
  rw [F0]; linarith

def major (δ u : ℝ) := 1/(u+δ) + 1/(1-u+δ)

lemma density_pos {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ density u :=
  mul_nonneg hu.1 (sub_nonneg.mpr hu.2)

lemma density_major {δ u : ℝ} (hδ : 0 < δ) (hu : u ∈ Icc (0:ℝ) 1) :
    1/(density u+δ) ≤ major δ u := by
  have h₁ := add_pos_of_nonneg_of_pos hu.1 hδ
  have h₂ := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2) hδ
  have h₃ := add_pos_of_nonneg_of_pos (density_pos hu) hδ
  have h := mul_nonneg hδ.le (density_pos hu)
  unfold major
  field_simp
  unfold density at *
  nlinarith [sq_nonneg δ]

lemma inner_bound {s δ u : ℝ} (hs : 0 < s) (hδ : 0 < δ) (he : s*δ^2 = 1)
    (hu : u ∈ Icc (0:ℝ) 1) :
    (∫ v in u..1, K s u v) ≤ (12*exp 1/s) * major δ u := by
  let t := s * (density u + δ) / 12
  have h := add_pos_of_nonneg_of_pos (density_pos hu) hδ
  have ht : 0 < t := by unfold t; positivity
  calc
    _ ≤ ∫ v in u..1, exp 1 * exp (-t*(v-u)) := by
      apply integral_mono_on hu.2 ((K_cont s u).intervalIntegrable _ _)
        ((show Continuous fun v => exp 1 * exp (-t*(v-u)) by fun_prop).intervalIntegrable _ _)
      exact fun v hv => line_bound hs he hu.1 hv.2 hv.1
    _ ≤ exp 1 * (1/t) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (linear_integral ht) (exp_pos _).le
    _ = (12*exp 1/s) * (1/(density u+δ)) := by unfold t; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (density_major hδ hu) (by positivity)

end P2143.Laplace
end


/- Pairs.lean -/

noncomputable section
open Real Set intervalIntegral
namespace P2143.Laplace

lemma full_bound {f : ℝ → ℝ} {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) :
    (∫ u in a..1, f u) ≤ ∫ u in (0:ℝ)..1, f u := by
  have h₁ := hf.mono (Icc_subset_Icc (le_refl _) ha.2)
  have h₂ := hf.mono (Icc_subset_Icc ha.1 (le_refl _))
  rw [← integral_add_adjacent_intervals (h₁.intervalIntegrable_of_Icc ha.1)
    (h₂.intervalIntegrable_of_Icc ha.2)]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ha.1
    fun x hx => hp x ⟨hx.1,hx.2.trans ha.2⟩)

lemma major_cont {δ : ℝ} (h : 0 < δ) : ContinuousOn (major δ) (Icc 0 1) := by
  have a : ∀ x ∈ Icc (0:ℝ) 1, x + δ ≠ 0 := fun _ hx =>
    (add_pos_of_nonneg_of_pos hx.1 h).ne'
  have b : ∀ x ∈ Icc (0:ℝ) 1, 1-x+δ ≠ 0 := fun _ hx =>
    (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx.2) h).ne'
  unfold major
  exact (continuousOn_const.div (by fun_prop) a).add (continuousOn_const.div (by fun_prop) b)

lemma major_int {δ : ℝ} (h : 0 < δ) :
    (∫ u in (0:ℝ)..1, major δ u) = 2*(log (1+δ) - log δ) := by
  let F := fun u : ℝ => log (u+δ) - log (1-u+δ)
  have d (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : HasDerivAt F (major δ u) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have a := add_pos_of_nonneg_of_pos hu.1 h
    have b := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2) h
    convert! (((hasDerivAt_id' u).add_const δ).log a.ne').fun_sub
      (((((hasDerivAt_id' u).const_sub 1).add_const δ)).log b.ne') using 1
    unfold major
    ring
  rw [integral_eq_sub_of_hasDerivAt d ((major_cont h).intervalIntegrable_of_Icc zero_le_one)]
  simp [F]; ring

def inner (s : ℝ) (f : ℝ → ℝ) (u : ℝ) := ∫ v in u..1, K s u v * f v
def pair (s : ℝ) (f : ℝ → ℝ) (a : ℝ) := ∫ u in a..1, inner s f u

lemma tail_cont {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun u => ∫ v in u..1, f v) := by
  simp_rw [integral_symm (1:ℝ)]
  exact (continuous_primitive (μ := MeasureTheory.volume) hf.intervalIntegrable 1).neg

lemma inner_cont (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (inner s f) := by
  have h : inner s f = fun u => exp (s * phase u) *
      ∫ v in u..1, exp (-s * phase v) * f v := by
    funext u
    rw [inner,← integral_const_mul]
    apply integral_congr
    intro v _
    dsimp only
    rw [K,← mul_assoc,← exp_add]
    ring_nf
  rw [h]
  exact Continuous.mul (by fun_prop) (tail_cont (by fun_prop))

def budget (x : ℝ) := 24 * exp 1 * (1+3*x)

lemma pair_bound {x a B : ℝ} (hx : 0 ≤ x) (ha : a ∈ Icc (0:ℝ) 1) (hb : 0 ≤ B)
    {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ v ∈ Icc (0:ℝ) 1, f v ∈ Icc 0 B) :
    pair (exp (6*x)) f a ∈ Icc 0 (B * (budget x / exp (6*x))) := by
  let s := exp (6*x)
  let δ := exp (-(3*x))
  have hs : 0 < s := exp_pos _
  have hd : 0 < δ := exp_pos _
  have he : s*δ^2 = 1 := by
    unfold s δ
    rw [sq,← exp_add,← exp_add,show 6*x + (-(3*x) + -(3*x)) = 0 by ring,exp_zero]
  have hi (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ inner s f u :=
    intervalIntegral.integral_nonneg hu.2 fun v hv =>
      mul_nonneg (exp_pos _).le (h v ⟨hu.1.trans hv.1,hv.2⟩).1
  refine ⟨intervalIntegral.integral_nonneg ha.2
    (fun u hu => hi u ⟨ha.1.trans hu.1,hu.2⟩),?_⟩
  let A := B * (12 * exp 1 / s)
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    pair s f a ≤ ∫ u in (0:ℝ)..1, inner s f u := full_bound ha (inner_cont s hc).continuousOn hi
    _ ≤ ∫ u in (0:ℝ)..1, A * major δ u := by
      apply integral_mono_on zero_le_one ((inner_cont s hc).intervalIntegrable _ _)
        ((continuousOn_const.mul (major_cont hd)).intervalIntegrable_of_Icc zero_le_one)
      intro u hu
      calc
        inner s f u ≤ ∫ v in u..1, B * K s u v := by
          apply integral_mono_on hu.2 (((K_cont s u).mul hc).intervalIntegrable _ _)
            ((continuous_const.mul (K_cont s u)).intervalIntegrable _ _)
          intro v hv
          simp only [Pi.mul_apply]
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (h v ⟨hu.1.trans hv.1,hv.2⟩).2 (exp_pos _).le
        _ ≤ _ := by
          simp only [Pi.mul_apply,integral_const_mul,mul_assoc]
          exact mul_le_mul_of_nonneg_left (inner_bound hs hd he hu) hb
    _ ≤ A * (2 * (1+3*x)) := by
      rw [integral_const_mul,major_int hd]
      have hle : δ ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hlog : log δ = -(3*x) := log_exp _
      apply mul_le_mul_of_nonneg_left _ hA
      linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+δ)]
    _ = B * (budget x / s) := by unfold A budget; ring

end P2143.Laplace
end


/- Layers.lean -/

/-! The integrals D_k in (2), in nested order. The right endpoint
weight uses phase (1-b) = 1/6 - phase b. -/
noncomputable section
open Real Set intervalIntegral Filter LogScale Polynomial
open scoped Topology
namespace P2143.Laplace

def tail (s : ℝ) : ℕ → Fn
  | 0 => fun a => ∫ b in a..1, weight s (1-b)
  | k+1 => pair s (tail s k)

def D (s : ℝ) (k : ℕ) := ∫ a in (0:ℝ)..1, weight s a * tail s k a
def L (k : ℕ) (x : ℝ) := exp (6*x) ^ (k+2) * D (exp (6*x)) k

lemma reflected (x : ℝ) : phase (1-x) = 1/6 - phase x := by unfold phase; ring

lemma tail_continuous (s : ℝ) (k : ℕ) : Continuous (tail s k) := by
  induction k with
  | zero => exact tail_cont (show Continuous (fun b => weight s (1-b)) by fun_prop)
  | succ k ih => exact tail_cont (inner_cont s ih)

lemma tail_bound (k : ℕ) {x a : ℝ} (hx : 0 ≤ x) (ha : a ∈ Icc (0:ℝ) 1) :
    tail (exp (6*x)) k a ∈ Icc 0 (3 / exp (6*x) * (budget x / exp (6*x)) ^ k) := by
  induction k generalizing a with
  | zero =>
    simp only [tail,pow_zero,mul_one,integral_comp_sub_left (weight (exp (6*x))) 1,sub_self]
    have hr : 1-a ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
    have hw : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ weight (exp (6*x)) u :=
      fun u hu => mul_nonneg hu.1 (exp_pos _).le
    refine ⟨intervalIntegral.integral_nonneg hr.1
      (fun u hu => hw _ ⟨hu.1,hu.2.trans hr.2⟩),?_⟩
    apply le_trans _ (endpoint (exp_pos _))
    have c := weight_cont (exp (6*x))
    rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 (1-a))
      (c.intervalIntegrable (1-a) 1)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hr.2
      fun u hu => hw _ ⟨hr.1.trans hu.1,hu.2⟩)
  | succ k ih =>
    rw [tail,pow_succ,← mul_assoc]
    exact pair_bound hx ha (by unfold budget; positivity) (tail_continuous _ _) (fun _ e => ih e)

lemma D_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    D (exp (6*x)) k ∈ Icc 0 (3 / exp (6*x) * (budget x / exp (6*x)) ^ k *
      (3 / exp (6*x))) := by
  let s := exp (6*x)
  let B := 3 / s * (budget x / s) ^ k
  have hB : 0 ≤ B := by unfold B s budget; positivity
  have hw : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ weight s u :=
    fun u hu => mul_nonneg hu.1 (exp_pos _).le
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun u hu =>
    mul_nonneg (hw u hu) (tail_bound k hx hu).1,?_⟩
  calc
    D s k ≤ ∫ a in (0:ℝ)..1, B * weight s a := by
      apply integral_mono_on zero_le_one
        (((weight_cont s).mul (tail_continuous s k)).intervalIntegrable _ _)
        ((continuous_const.mul (weight_cont s)).intervalIntegrable _ _)
      intro u hu
      change weight s u * tail s k u ≤ B * weight s u
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (tail_bound k hx hu).2 (hw u hu)
    _ ≤ B * (3/s) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (endpoint (exp_pos _)) hB

/-- Uniform in k. No asymptotic expansion is used for this estimate. -/
theorem layer_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖L k x‖ ≤ 9 * budget x ^ k := by
  obtain ⟨a,b⟩ := D_bound k hx
  rw [L, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) a)]
  refine (mul_le_mul_of_nonneg_left b (pow_nonneg (exp_pos _).le (k+2))).trans ?_
  rw [pow_add,div_pow]
  field_simp
  exact le_of_eq (by ring)

lemma budget_small : ∀ᶠ x in atTop, budget x ≤ exp x := by
  let p : ℝ[X] := C (24*exp 1) * (1 + C 3 * X)
  filter_upwards [p.tendsto_div_exp_atTop.eventually_lt_const zero_lt_one] with x hx
  have h := (div_lt_one (exp_pos x)).mp hx
  simpa [budget,p] using h.le

theorem uniform_majorant :
    ∀ᶠ x in atTop, ∀ i, ‖layerTerm L i x‖ ≤ 9 / exp x ^ i := by
  filter_upwards [budget_small, eventually_ge_atTop 0] with x he hx i
  rw [layerTerm,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_div,
    norm_pow,Real.norm_eq_abs (exp x),abs_of_pos (exp_pos _)]
  have e := (layer_bound i hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold budget; positivity) he i)
      (by norm_num : (0:ℝ) ≤ 9))
  refine (div_le_div_of_nonneg_right e (by positivity : (0:ℝ) ≤ exp x ^ (2*i))).trans ?_
  rw [mul_comm 2 i,pow_mul]; field_simp; exact le_rfl

/-- The two analytic tasks left are the identity with the combinatorial
function and the fixed-k estimates. The infinite summation is unconditional. -/
theorem reduction (V : ℕ → Row)
    (identity : ∀ᶠ x in atTop, HasSum (fun k => layerTerm L k x) (normalized x))
    (fixed : ∀ k, Expansion (L k) (V k))
    (degree : ∀ k j m, k < m → (V k j).coeff m = 0)
    (leading : ∀ k, (V k 0).coeff k ≠ 0) :
    ¬ DFiniteAtZero (omegaFun 0) :=
  not_dfinite_of_expansion
    (merge_expansion _ _ _ fixed identity ⟨9,by norm_num,uniform_majorant⟩)
    (merged_staircase V degree leading)

end P2143.Laplace
end


/- Lower.lean -/

/-! Positive lower bounds without Mellin inversion. -/
noncomputable section
open Real Set intervalIntegral Filter LogScale
open scoped Topology
namespace P2143.Laplace

lemma cut {a b c d : ℝ} {f : Fn} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hf : Continuous f) (hn : ∀ x ∈ Icc a d, 0 ≤ f x) :
    (∫ x in b..c, f x) ≤ ∫ x in a..d, f x := by
  have i : ∀ u v, IntervalIntegrable f MeasureTheory.volume u v := hf.intervalIntegrable
  rw [← integral_add_adjacent_intervals (i a b) (i b d),
      ← integral_add_adjacent_intervals (i b c) (i c d)]
  exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hcd fun x hx =>
    hn x ⟨hab.trans (hbc.trans hx.1),hx.2⟩)).trans
      (le_add_of_nonneg_left (intervalIntegral.integral_nonneg hab fun x hx =>
        hn x ⟨hx.1,hx.2.trans (hbc.trans hcd)⟩))

def width (x : ℝ) := exp (-(3*x))
def c₀ := exp (-1)/2
lemma c₀_pos : 0 < c₀ := by unfold c₀; positivity

lemma unit_width (x : ℝ) : exp (6*x) * width x ^ 2 = 1 := by
  unfold width
  rw [sq,← exp_add,← exp_add,show 6*x + (-(3*x) + -(3*x)) = 0 by ring,exp_zero]

lemma edge_lower (x : ℝ) :
    c₀ / exp (6*x) ≤ ∫ u in (0:ℝ)..width x, weight (exp (6*x)) u := by
  have hw : 0 < width x := exp_pos _
  have h : (∫ u in (0:ℝ)..width x, u * exp (-1)) ≤
      ∫ u in (0:ℝ)..width x, weight (exp (6*x)) u := by
    apply integral_mono_on hw.le ((show Continuous fun u : ℝ => u * exp (-1) by
      fun_prop).intervalIntegrable _ _) ((weight_cont _).intervalIntegrable _ _)
    intro u hu
    have ha : phase u ≤ width x ^ 2 := by
      unfold phase
      nlinarith [hu.1,hu.2,pow_nonneg hu.1 3]
    have hb := mul_le_mul_of_nonneg_left ha (exp_pos (6*x)).le
    rw [unit_width] at hb
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hu.1
  refine le_trans (le_of_eq ?_) h
  rw [intervalIntegral.integral_mul_const,integral_id]
  unfold c₀
  field_simp
  simpa only [zero_pow (by decide : 2 ≠ 0),sub_zero] using (unit_width x).symm

lemma phase_upper {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hle : v ≤ 2*u) :
    phase v - phase u ≤ 2*u*(v-u) := by
  have h3 := pow_le_pow_left₀ hu hv 3
  have h2 := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hle)
  unfold phase
  nlinarith

/-- Use one interval of length 1/(s u) starting at u. -/
lemma inner_lower {s u b A : ℝ} {f : Fn}
    (hs : 0 < s) (hu : 0 < u) (hsize : 1 ≤ s * u^2)
    (hb : 2*u ≤ b) (hb1 : b ≤ 1) (hc : Continuous f)
    (hf : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ f v)
    (hl : ∀ v ∈ Icc (0:ℝ) b, A ≤ f v) (hA : 0 ≤ A) :
    (exp (-2) * A / s) * (1/u) ≤ inner s f u := by
  let t := u + 1/(s*u)
  have ht : u ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : t ≤ 2*u := by
    have a : 1/(s*u) ≤ u := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    unfold t; linarith
  have e (v : ℝ) (hv : v ∈ Icc u t) : -2 ≤ -s * (phase v - phase u) := by
    have hc' := mul_le_mul_of_nonneg_left (phase_upper hu.le hv.1 (hv.2.trans ht')) hs.le
    have hg : v-u ≤ 1/(s*u) := by unfold t at hv; linarith [hv.2]
    have he := (le_div_iff₀ (by positivity : 0 < s*u)).mp hg
    nlinarith
  have cg : Continuous (fun v => K s u v * f v) := (K_cont s u).mul hc
  calc
    _ = ∫ _ in u..t, exp (-2) * A := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold t; ring
    _ ≤ ∫ v in u..t, K s u v * f v := by
      apply integral_mono_on ht intervalIntegrable_const (cg.intervalIntegrable _ _)
      intro v hv
      exact mul_le_mul (exp_le_exp.mpr (e v hv))
        (hl v ⟨hu.le.trans hv.1,hv.2.trans (ht'.trans hb)⟩) hA (exp_pos _).le
    _ ≤ _ := cut le_rfl ht (ht'.trans (hb.trans hb1)) cg
      (fun v hv => mul_nonneg (exp_pos _).le (hf v ⟨hu.le.trans hv.1,hv.2⟩))

lemma pair_lower {s a b A : ℝ} {f : Fn}
    (hs : 0 < s) (ha : 0 < a) (hsize : 1 ≤ s*a^2)
    (hab : a ≤ b/2) (hb : b ≤ 1) (hc : Continuous f)
    (hf : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ f v)
    (hl : ∀ v ∈ Icc (0:ℝ) b, A ≤ f v) (hA : 0 ≤ A)
    {y : ℝ} (hy : y ∈ Icc 0 a) :
    exp (-2)*A/s * (log (b/2)-log a) ≤ pair s f y := by
  have ci : ContinuousOn (fun u => 1/u) (Icc a (b/2)) :=
    continuousOn_const.div continuousOn_id (fun _ h => (ha.trans_le h.1).ne')
  have dt (u : ℝ) (h : u ∈ uIcc a (b/2)) : HasDerivAt log (1/u) u := by
    rw [uIcc_of_le hab] at h
    simpa using ((hasDerivAt_id' u).log (ha.trans_le h.1).ne')
  rw [← integral_eq_sub_of_hasDerivAt dt (ci.intervalIntegrable_of_Icc hab),← integral_const_mul]
  apply le_trans _ (cut hy.2 hab (by linarith : b/2 ≤ 1) (inner_cont s hc) (by
    intro u hu
    exact intervalIntegral.integral_nonneg hu.2 fun v hv =>
      mul_nonneg (exp_pos _).le (hf v ⟨hy.1.trans (hu.1.trans hv.1),hv.2⟩)))
  apply integral_mono_on hab ((continuousOn_const.mul ci).intervalIntegrable_of_Icc hab)
    ((inner_cont s hc).intervalIntegrable _ _)
  intro u hu
  exact inner_lower hs (ha.trans_le hu.1)
    (hsize.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hu.1 2) hs.le))
    (by linarith [hu.2]) hb hc hf hl hA

end P2143.Laplace
end


/- Band.lean -/

/-! To get a logarithm per pair, divide the log coordinate into bands.
The constant is positive for each fixed k but need not be uniform in k. -/
noncomputable section
open Real Set intervalIntegral Filter LogScale
open scoped Topology
namespace P2143.Laplace

def band (a x : ℝ) := exp (-(a*x))

lemma band_small {a : ℝ} (ha : 0 < a) : ∀ᶠ x in atTop, band a x ≤ 1/2 := by
  have h : Tendsto (fun x => exp (a*x)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  filter_upwards [h.eventually (eventually_ge_atTop 2)] with x hx
  rw [band,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hx

lemma width_le {x a : ℝ} (hx : 0 ≤ x) (ha : a ≤ 3) : width x ≤ band a x := by
  rw [width,band,exp_le_exp]
  nlinarith

lemma bands {a : ℝ} (ha : 0 < a) : ∀ᶠ x in atTop,
    band a x ≤ band (a/2) x / 2 ∧
    a/4*x ≤ log (band (a/2) x / 2) - log (band a x) := by
  filter_upwards [eventually_ge_atTop (log 2 / (a/4)),eventually_ge_atTop 0] with x hx hx'
  have h := (div_le_iff₀ (by positivity : (0:ℝ)<a/4)).mp hx
  have le : a/4*x ≤ log (band (a/2) x / 2) - log (band a x) := by
    unfold band
    rw [log_div (exp_ne_zero _) (by norm_num),log_exp,log_exp]
    linarith
  refine ⟨?_,le⟩
  exact (log_le_log_iff (show 0 < band a x from exp_pos _) (by unfold band; positivity)).mp
    (by nlinarith [mul_nonneg ha.le hx'])

theorem tail_lower (k : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, ∀ y ∈ Icc 0 (band a x),
      c * x^k / exp (6*x)^(k+1) ≤ tail (exp (6*x)) k y := by
  induction k generalizing a with
  | zero =>
    refine ⟨c₀,c₀_pos,?_⟩
    filter_upwards [eventually_ge_atTop 0,band_small ha] with x hx hb y hy
    simp only [tail,pow_zero,mul_one,Nat.zero_add,pow_one,integral_comp_sub_left (weight (exp (6*x))) 1,sub_self]
    have hw := width_le hx ha'
    apply (edge_lower x).trans
    exact cut le_rfl (exp_pos _).le (by linarith [hy.2]) (weight_cont _)
      (fun u hu => mul_nonneg hu.1 (exp_pos _).le)
  | succ k ih =>
    obtain ⟨c,hc,he⟩ := ih (a := a/2) (by positivity) (by linarith)
    refine ⟨exp (-2)*c*(a/4),by positivity,?_⟩
    filter_upwards [he,bands ha,band_small (show 0 < a/2 by positivity),eventually_ge_atTop 0]
      with x e hband hb hx y hy
    have hsize : 1 ≤ exp (6*x) * band a x ^ 2 := by
      rw [← unit_width x]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le
        (width_le hx ha') _) (exp_pos _).le
    have hh := pair_lower (exp_pos _) (exp_pos _) hsize hband.1 (by linarith : band (a/2) x ≤ 1)
      (tail_continuous (exp (6*x)) k) (fun _ hu => (tail_bound k hx hu).1)
      e (by positivity) hy
    apply le_trans _ hh
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hband.2 (by positivity))
    rw [pow_succ x k,pow_succ _ (k+1)]
    ring

theorem layer_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, c * x^k ≤ L k x := by
  obtain ⟨c,hc,e⟩ := tail_lower k (a := 3) (by norm_num) le_rfl
  refine ⟨c*c₀,mul_pos hc c₀_pos,?_⟩
  filter_upwards [e,eventually_ge_atTop 0] with x he hx
  let s := exp (6*x)
  let A := c * x^k / s^(k+1)
  have ha : 0 ≤ A := by unfold A s; positivity
  have hw : 0 ≤ width x := (exp_pos _).le
  have hw' : width x ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h : A * (c₀/s) ≤ D s k := by
    apply le_trans (mul_le_mul_of_nonneg_left (edge_lower x) ha)
    rw [← integral_const_mul]
    have cc := (weight_cont s).mul (tail_continuous s k)
    apply le_trans _ (cut le_rfl hw hw' cc (by
      intro u hu
      exact mul_nonneg (mul_nonneg hu.1 (exp_pos _).le) (tail_bound k hx hu).1))
    apply integral_mono_on hw ((continuous_const.mul (weight_cont s)).intervalIntegrable _ _)
      (cc.intervalIntegrable _ _)
    intro u hu
    change A * weight s u ≤ weight s u * tail s k u
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (he u hu) (mul_nonneg hu.1 (exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by unfold s; positivity : 0 ≤ s^(k+2)))
  unfold A
  have hs : 0 < s := exp_pos _
  rw [pow_succ s (k+1)]
  field_simp
  exact le_of_eq (by ring)

end P2143.Laplace
end


/- Leading.lean -/

noncomputable section
open Real Filter LogScale Polynomial
open scoped Topology
namespace P2143.Laplace

/-- The top log coefficient cannot vanish. No value for the coefficient is assumed. -/
lemma nonzero_top {k : ℕ} {p : ℝ[X]}
    (h : Tendsto (fun x => L k x - p.eval x) atTop (𝓝 0))
    (hd : ∀ m > k, p.coeff m = 0) : p.coeff k ≠ 0 := by
  intro bad
  have hlt : p.degree < (X^k : ℝ[X]).degree := by
    rw [degree_X_pow,degree_lt_iff_coeff_zero]
    intro m hm
    rcases hm.eq_or_lt with a|a
    · rwa [← a]
    · exact hd m a
  have small := p.div_tendsto_atTop_zero_of_degree_lt (X^k) hlt
  obtain ⟨c,hc,low⟩ := layer_lower k
  have hpos : 0 < c/2 := by positivity
  obtain ⟨x,⟨⟨a,b⟩,d⟩,e⟩ := (((low.and (h.eventually_lt_const hpos)).and
    (small.eventually_lt_const hpos)).and (eventually_ge_atTop 1)).exists
  simp only [eval_pow,eval_X] at d
  have u := one_le_pow₀ (n := k) e
  have t := (div_lt_iff₀ (by linarith : 0 < x^k)).mp d
  nlinarith

theorem reduction_value_only (V : ℕ → Row)
    (identity : ∀ᶠ x in atTop, HasSum (fun k => layerTerm L k x) (normalized x))
    (fixed : ∀ k, Expansion (L k) (V k))
    (degree : ∀ k j m, k < m → (V k j).coeff m = 0) :
    ¬ DFiniteAtZero (omegaFun 0) :=
  reduction V identity fixed degree (fun k =>
    nonzero_top (p := V k 0) (fixed k 0) (degree k 0))

end P2143.Laplace
end


/- Iteration.lean -/

/-! Convergence of the successive substitutions for the Volterra equation. -/
noncomputable section
open Real Set intervalIntegral Filter LogScale
open scoped Topology
namespace P2143.Laplace

lemma blend {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) {f g h : Fn} {c d : ℝ}
    (hg : Continuous g) (hh : Continuous h)
    (e : ∀ u ∈ Icc a 1, f u = c * g u + d * h u) :
    (∫ u in a..1, f u) = c * (∫ u in a..1, g u) + d * (∫ u in a..1, h u) := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add (f := fun x => c * g x) (g := fun x => d * h x)
    ((continuous_const.mul hg).intervalIntegrable _ _)
    ((continuous_const.mul hh).intervalIntegrable _ _)]
  apply integral_congr
  rw [uIcc_of_le ha.2]
  exact e

lemma pair_blend {s a c d : ℝ} (ha : a ∈ Icc (0:ℝ) 1) {f g h : Fn}
    (hg : Continuous g) (hh : Continuous h)
    (e : ∀ u ∈ Icc (0:ℝ) 1, f u = c * g u + d * h u) :
    pair s f a = c * pair s g a + d * pair s h a := by
  apply blend ha (inner_cont s hg) (inner_cont s hh)
  intro u hu
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hu.1,hu.2⟩
  apply blend hu' ((K_cont s u).mul hg) ((K_cont s u).mul hh)
  intro v hv
  change K s u v * f v = c * (K s u v * g v) + d * (K s u v * h v)
  rw [e v ⟨hu'.1.trans hv.1,hv.2⟩]
  ring

lemma pair_abs {s a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) {f : Fn} (hf : Continuous f) :
    |pair s f a| ≤ pair s (fun v => |f v|) a := by
  refine (abs_integral_le_integral_abs ha.2).trans ?_
  apply integral_mono_on ha.2 ((inner_cont s hf).abs.intervalIntegrable _ _)
    ((inner_cont s hf.abs).intervalIntegrable _ _)
  intro u hu
  change |inner s f u| ≤ inner s (fun v => |f v|) u
  unfold inner
  apply (abs_integral_le_integral_abs hu.2).trans
  exact le_of_eq (integral_congr (fun v _ => by
    rw [abs_mul,abs_of_pos (show 0 < K s u v from exp_pos _)]))

def iteratePair (s t : ℝ) (f : Fn) : ℕ → Fn
  | 0 => f
  | n+1 => fun a => t * pair s (iteratePair s t f n) a

lemma iter_cont {s t : ℝ} {f : Fn} (hf : Continuous f) (n : ℕ) :
    Continuous (iteratePair s t f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact continuous_const.mul (tail_cont (inner_cont s ih))

lemma iter_split {s t : ℝ} {f : Fn} (hf : Continuous f)
    (eqn : ∀ a ∈ Icc (0:ℝ) 1, f a = tail s 0 a + t * pair s f a)
    (n : ℕ) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    iteratePair s t f n a = t^n * tail s n a + 1 * iteratePair s t f (n+1) a := by
  induction n generalizing a with
  | zero => simpa only [iteratePair,pow_zero,one_mul] using eqn a ha
  | succ n ih =>
    change t * pair s (iteratePair s t f n) a =
      t^(n+1) * pair s (tail s n) a + 1 * (t * pair s (iteratePair s t f (n+1)) a)
    rw [pair_blend ha (tail_continuous s n) (iter_cont hf (n+1)) ih,pow_succ]
    ring

lemma iter_bound {x t B : ℝ} (hx : 0 ≤ x)
    (ht : |t| * (budget x / exp (6*x)) ≤ 1/2)
    {f : Fn} (hf : Continuous f) (hb : 0 ≤ B) (bound : ∀ a ∈ Icc (0:ℝ) 1, ‖f a‖ ≤ B)
    (n : ℕ) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    ‖iteratePair (exp (6*x)) t f n a‖ ≤ B * (1/2:ℝ)^n := by
  induction n generalizing a with
  | zero => simpa only [iteratePair,pow_zero,mul_one] using bound a ha
  | succ n ih =>
    have hc := iter_cont (s := exp (6*x)) (t := t) hf n
    have le := (pair_abs (s := exp (6*x)) ha hc).trans
      (pair_bound hx ha (by positivity : 0 ≤ B * (1/2:ℝ)^n) hc.abs
        (fun v hv => ⟨abs_nonneg _,by simpa only [Real.norm_eq_abs] using ih v hv⟩)).2
    rw [iteratePair,Real.norm_eq_abs,abs_mul,pow_succ,← mul_assoc]
    apply (mul_le_mul_of_nonneg_left le (abs_nonneg t)).trans
    convert mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ B * (1/2:ℝ)^n) using 1
    ring

end P2143.Laplace
end


/- Resolvent.lean -/

noncomputable section
open Real Set intervalIntegral Filter LogScale
open scoped Topology
namespace P2143.Laplace

def observe (s : ℝ) (f : Fn) := ∫ a in (0:ℝ)..1, weight s a * f a

lemma observe_limit {x t : ℝ} (hx : 0 ≤ x)
    (ht : |t| * (budget x / exp (6*x)) ≤ 1/2) {f : Fn} (hf : Continuous f) :
    Tendsto (fun n => observe (exp (6*x)) (iteratePair (exp (6*x)) t f n)) atTop (𝓝 0) := by
  let s := exp (6*x)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hb := (norm_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (weight_cont s).continuousOn
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  apply squeeze_zero_norm (a := fun n => C * (B * (1/2:ℝ)^n))
  · intro n
    unfold observe
    have h (u : ℝ) (hu : u ∈ uIoc (0:ℝ) 1) :
        ‖weight s u * iteratePair s t f n u‖ ≤ C * (B * (1/2:ℝ)^n) := by
      rw [uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
      rw [norm_mul]
      exact mul_le_mul (hC u hu') (iter_bound hx ht hf hb hB n u hu') (norm_nonneg _)
        ((norm_nonneg _).trans (hC u hu'))
    simpa only [sub_zero,abs_one,mul_one] using
      norm_integral_le_of_norm_le_const (f := fun u => weight s u * iteratePair s t f n u) h
  · simpa only [mul_zero] using (lim.const_mul B).const_mul C

def factor (x : ℝ) := -(exp (2*x))^2

lemma exp_two (x : ℝ) : exp (2*x) = exp x ^ 2 := by rw [two_mul,exp_add,sq]
lemma exp_six (x : ℝ) : exp (6*x) = exp (2*x) ^ 3 := by
  rw [show 6*x = (3:ℕ)*(2*x) by push_cast; ring,exp_nat_mul]

lemma term_form (x : ℝ) (n : ℕ) :
    layerTerm L n x = exp (6*x)^2 * (factor x^n * D (exp (6*x)) n) := by
  unfold layerTerm L factor
  rw [neg_eq_neg_one_mul ((exp (2*x))^2),mul_pow,exp_six,exp_two,pow_add,
    ← pow_mul,← pow_mul,← pow_mul]
  simp only [pow_mul]
  field_simp
  ring

theorem series_solution : ∀ᶠ x in atTop, ∀ f : Fn, Continuous f →
    (∀ a ∈ Icc (0:ℝ) 1, f a = tail (exp (6*x)) 0 a + factor x * pair (exp (6*x)) f a) →
    HasSum (fun k => layerTerm L k x) (exp (6*x)^2 * observe (exp (6*x)) f) := by
  filter_upwards [eventually_ge_atTop 0,budget_small,
    tendsto_exp_atTop.eventually (eventually_ge_atTop 2),uniform_majorant]
    with x hx hb he hm f hf eqn
  let s := exp (6*x)
  let t := factor x
  let R := fun n => s^2 * observe s (iteratePair s t f n)
  have ht : |t| * (budget x / exp (6*x)) ≤ 1/2 := by
    unfold t factor
    rw [abs_neg,abs_of_nonneg (sq_nonneg _),exp_six,exp_two]
    have h : exp x > 0 := exp_pos _
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left he h.le]
  have lim : Tendsto R atTop (𝓝 0) := by
    simpa only [mul_zero] using (observe_limit hx ht hf).const_mul (s^2)
  have diff (n : ℕ) : layerTerm L n x = R n - R (n+1) := by
    have e : observe s (iteratePair s t f n) =
        t^n * D s n + 1 * observe s (iteratePair s t f (n+1)) := by
      apply blend ⟨le_rfl,zero_le_one⟩ ((weight_cont s).mul (tail_continuous s n))
        ((weight_cont s).mul (iter_cont hf (n+1)))
      intro u hu
      change weight s u * iteratePair s t f n u = t^n * (weight s u * tail s n u) +
        1 * (weight s u * iteratePair s t f (n+1) u)
      rw [iter_split hf eqn n u hu]
      ring
    rw [term_form]
    change s^2 * (t^n * D s n) = _ - _
    unfold R
    rw [e]
    ring
  have hs : Summable (fun k => layerTerm L k x) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (by positivity : (0:ℝ) ≤ (exp x)⁻¹) (inv_lt_one_of_one_lt₀ (by linarith : 1 < exp x))).mul_left 9)
    intro i
    simpa only [inv_pow,div_eq_mul_inv] using hm i
  apply hs.hasSum_iff_tendsto_nat.mpr
  simp_rw [diff,Finset.sum_range_sub']
  have hzero : R 0 = s^2 * observe s f := by simp only [R,iteratePair]
  simpa only [sub_zero,hzero] using (tendsto_const_nhds (x := R 0)).sub lim

end P2143.Laplace
end


/- Backward.lean -/

/-! Backward form of the two-state propagation system. -/
noncomputable section
open Real Set intervalIntegral Filter LogScale
open scoped Topology
namespace P2143.Laplace

structure System (s t : ℝ) (V W : Fn) : Prop where
  cont : Continuous V
  stopV : V 1 = 0
  stopW : W 1 = 0
  dV : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt V (-(1-u) - s * density u * V u - W u) u
  dW : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt W (-t * V u) u

def scale (s u : ℝ) := exp (-s * (1/6-phase u))
def scaled (s : ℝ) (V : Fn) (u : ℝ) := scale s u * V u

lemma scaled_cont {s : ℝ} {V : Fn} (h : Continuous V) : Continuous (scaled s V) := by
  exact (show Continuous (scale s) by unfold scale; fun_prop).mul h

lemma scale_deriv (s u : ℝ) : HasDerivAt (scale s) (scale s u * (s * density u)) u := by
  have hp : HasDerivAt phase (density u) u := by
    convert! ((((hasDerivAt_id' u).fun_pow 2).div_const 2).sub
      (((hasDerivAt_id' u).fun_pow 3).div_const 3)) using 1
    norm_num [density]
    ring
  convert! (((hp.const_sub (1/6)).const_mul (-s)).exp) using 1
  unfold scale
  ring

variable {s t : ℝ} {V W : Fn}

lemma System.eliminate (sys : System s t V W) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    scale s u * W u = t * inner s (scaled s V) u := by
  have h := integral_eq_sub_of_hasDerivAt (a := u) (b := 1) (f := W)
    (f' := fun v => -t * V v) (fun v hv => by
      rw [uIcc_of_le hu.2] at hv
      exact sys.dW v ⟨hu.1.trans hv.1,hv.2⟩)
    ((continuous_const.mul sys.cont).intervalIntegrable _ _)
  rw [integral_const_mul,sys.stopW] at h
  have he : W u = t * (∫ v in u..1, V v) := by linarith
  have hk (v : ℝ) : K s u v * scaled s V v = scale s u * V v := by
    unfold K scaled scale
    rw [← mul_assoc,← exp_add]
    congr 2
    ring
  rw [he,inner]
  simp_rw [hk,integral_const_mul]
  ring

lemma System.fixed (sys : System s t V W) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    scaled s V a = tail s 0 a + t * pair s (scaled s V) a := by
  let g := fun u => weight s (1-u)
  let k := inner s (scaled s V)
  have hg : Continuous g := by unfold g; fun_prop
  have hk : Continuous k := inner_cont _ (scaled_cont sys.cont)
  have hd (u : ℝ) (hu : u ∈ uIcc a 1) :
      HasDerivAt (fun v => -scaled s V v) (g u + t * k u) u := by
    rw [uIcc_of_le ha.2] at hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hu.1,hu.2⟩
    convert! ((scale_deriv s u).mul (sys.dV u hu')).neg using 1
    unfold g k weight
    rw [← sys.eliminate hu',reflected]
    unfold scale
    ring
  have h := integral_eq_sub_of_hasDerivAt (f' := fun u => g u + t * k u) hd
    ((hg.add (continuous_const.mul hk)).intervalIntegrable _ _)
  rw [integral_add (f := g) (g := fun u => t * k u) (hg.intervalIntegrable _ _) ((continuous_const.mul hk).intervalIntegrable _ _),
    integral_const_mul,show scaled s V 1 = 0 by simp [scaled,sys.stopV],neg_zero,zero_sub,neg_neg] at h
  rw [tail,pair]
  exact h.symm

def Representation (x : ℝ) : Prop :=
  ∃ V W : Fn, System (exp (6*x)) (factor x) V W ∧
    (omegaFun 0 (-(exp (2*x):ℂ))).re = 1 + exp (2*x) +
      exp (2*x)^4 * (∫ a in (0:ℝ)..1, a * V a)

lemma scaled_observe (s : ℝ) (V : Fn) :
    observe s (scaled s V) = exp (-s/6) * (∫ a in (0:ℝ)..1, a * V a) := by
  rw [observe,← integral_const_mul]
  apply integral_congr
  intro a _
  unfold weight scaled scale
  dsimp only
  rw [mul_comm (exp (-s * (1/6-phase a))),mul_mul_mul_comm,← exp_add]
  rw [show -s * phase a + -s * (1/6-phase a) = -s/6 by ring]
  ring

theorem layer_identity (h : ∀ᶠ x in atTop, Representation x) :
    ∀ᶠ x in atTop, HasSum (fun k => layerTerm L k x) (normalized x) := by
  filter_upwards [h,series_solution] with x hr e
  obtain ⟨V,W,sys,eq⟩ := hr
  have aux := e _ (scaled_cont sys.cont) sys.fixed
  rw [scaled_observe] at aux
  convert! aux using 1
  unfold normalized
  dsimp only
  rw [eq,exp_six]
  ring

theorem reduction_system (V : ℕ → Row)
    (rep : ∀ᶠ x in atTop, Representation x)
    (fixed : ∀ k, Expansion (L k) (V k))
    (degree : ∀ k j m, k < m → (V k j).coeff m = 0) :
    ¬ DFiniteAtZero (omegaFun 0) :=
  reduction_value_only V (layer_identity rep) fixed degree

end P2143.Laplace
end
