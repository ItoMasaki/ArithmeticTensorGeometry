import PrecisionBatchView

/-! Allocate enough positions for each branch. A single binary selector
can also record the number of reserved slots on one distinguished branch. -/
noncomputable section
namespace ATG.Precision.Batching
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {k n m : ℕ}

theorem assign_slots (count : I → ℕ) (fit : (∑ p, count p) ≤ m) :
    ∃ b : Fin m → I, ∀ p, count p ≤ Fintype.card {j // b j = p} := by
  let D := Σ p, Fin (count p)
  have room : Fintype.card D ≤ Fintype.card (Fin m) := by
    simpa only [D,Fintype.card_sigma,Fintype.card_fin] using fit
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
  let b : Fin m → I := Function.extend e Sigma.fst (fun _ => Classical.arbitrary I)
  have left (d : D) : b (e d) = d.1 := e.injective.extend_apply _ _ _
  refine ⟨b,fun p => ?_⟩
  let ins (v : Fin (count p)) : {j // b j = p} := ⟨e ⟨p,v⟩,left ⟨p,v⟩⟩
  have hi : Function.Injective ins := by
    intro u v he
    exact eq_of_heq (Sigma.mk.inj (e.injective (congrArg Subtype.val he))).2
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

theorem shared_slots (h : I) (need : Tag I k n → I → ℕ) (q : Tag I k n → ℕ)
    (fit : ∀ a, (∑ p, need a p) + q a ≤ m) :
    ∃ f : Tag I k n → Tag I 1 m, (∀ a a', f a = f a' → q a = q a') ∧
      ∀ a p, need a p + (if p = h then q a else 0) ≤ Fintype.card (Fiber (f a) p) := by
  let count (a : Tag I k n) (p : I) := need a p + (if p = h then q a else 0)
  have room (a : Tag I k n) : (∑ p, count a p) ≤ m := by
    simpa [count,sum_add_distrib] using fit a
  choose b enough using fun a => assign_slots (count a) (room a)
  let bit (a : Tag I k n) (j : Fin m) : Fin (2^1) := if j.val < q a then 1 else 0
  let f (a : Tag I k n) : Tag I 1 m := fun j => (bit a j,b a j)
  have ordered (a a' : Tag I k n) (eq : f a = f a') : q a ≤ q a' := by
    by_contra! bad
    let j : Fin m := ⟨q a',bad.trans_le ((Nat.le_add_left _ _).trans (fit a))⟩
    have one : bit a j = 1 := if_pos bad
    have zero : bit a' j = 0 := if_neg (lt_irrefl _)
    exact one_ne_zero (one.symm.trans ((congrArg Prod.fst (congrFun eq j)).trans zero))
  exact ⟨f,fun a a' eq => le_antisymm (ordered a a' eq) (ordered a' a eq.symm),enough⟩

/-- Reserve a prefix of q full-support slots, followed by one delimiter.
The branch sequence itself now signals the prefix length, and no
selector bit is needed. -/
theorem marked_slots (h d : I) (hd : d ≠ h) (need : Tag I k n → I → ℕ)
    (q : Tag I k n → ℕ) (fit : ∀ a, (∑ p, need a p) + q a + 1 ≤ m) :
    ∃ f : Tag I k n → Tag I 0 m, (∀ a a', f a = f a' → q a = q a') ∧
      ∀ a p, need a p + (if p = h then q a else 0) ≤ Fintype.card (Fiber (f a) p) := by
  let size (a : Tag I k n) := m - (q a + 1)
  have room (a : Tag I k n) : (∑ p, need a p) ≤ size a := by
    unfold size
    have := fit a
    omega
  choose b enough using fun a => assign_slots (need a) (room a)
  let f (a : Tag I k n) (j : Fin m) : Fin (2^0) × I :=
    (0, if hf : j.val < q a then h else if hj : j.val = q a then d
        else b a ⟨j.val - (q a + 1),by unfold size; omega⟩)
  have firstBit (a : Tag I k n) (j : Fin m) (lt : j.val < q a) : (f a j).2 = h := by
    simp only [f,dif_pos lt]
  have ordered (a a' : Tag I k n) (eq : f a = f a') : q a ≤ q a' := by
    by_contra! bad
    let j : Fin m := ⟨q a',by have := fit a; omega⟩
    have mark : (f a' j).2 = d := by simp [f,j]
    exact hd (mark.symm.trans ((congrArg Prod.snd (congrFun eq.symm j)).trans (firstBit a j bad)))
  refine ⟨f,fun a a' eq => le_antisymm (ordered a a' eq) (ordered a' a eq.symm),?_⟩
  intro a p
  let extra := if p = h then q a else 0
  let rest := {j // b a j = p}
  have lt (t : Fin extra) : t.val < q a := by
    have := t.isLt
    unfold extra at this
    split at this <;> omega
  have pre (t : Fin extra) : t.val < m := by have := fit a; have := lt t; omega
  let early (t : Fin extra) : Fiber (f a) p := ⟨⟨t.val,pre t⟩,by
    rw [firstBit _ _ (lt t)]
    by_contra ne
    have := t.isLt
    simp [extra,Ne.symm ne] at this⟩
  let shift (j : Fin (size a)) : Fin m :=
    ⟨q a + 1 + j.val,by have h := j.isLt; unfold size at h; omega⟩
  have tail (j : Fin (size a)) : (f a (shift j)).2 = b a j := by
    have gt : q a < (shift j).val := by dsimp [shift]; omega
    simp only [f,dif_neg (not_lt.mpr gt.le),dif_neg gt.ne']
    congr 1
    exact Fin.ext (by simp [shift])
  let late (v : rest) : Fiber (f a) p := ⟨shift v.val,(tail v.val).trans v.property⟩
  let ins : rest ⊕ Fin extra → Fiber (f a) p := Sum.elim late early
  have separate (v : rest) (t : Fin extra) : late v ≠ early t := by
    intro eq
    have he : q a + 1 + v.val.val = t.val := congrArg (fun j => j.val.val) eq
    have := lt t
    omega
  have injective : Function.Injective ins := by
    rintro (v|t) (u|s) eq
    · have he : q a + 1 + v.val.val = q a + 1 + u.val.val := congrArg (fun j => j.val.val) eq
      exact congrArg Sum.inl (Subtype.ext (Fin.ext (Nat.add_left_cancel he)))
    · exact (separate v s eq).elim
    · exact (separate u t eq.symm).elim
    · exact congrArg Sum.inr (Fin.ext (congrArg (fun j => j.val.val) eq))
  have slots := Fintype.card_le_of_injective _ injective
  rw [Fintype.card_sum,Fintype.card_fin] at slots
  exact (Nat.add_le_add_right (enough a p) extra).trans slots

#print axioms assign_slots
#print axioms shared_slots
#print axioms marked_slots
end ATG.Precision.Batching
