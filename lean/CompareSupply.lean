import CompareFamilyClass
import CompareLabelClass

/-! The supply at selector length zero represents the direct sum
of the label powers. A common branch is unique whenever a site is
present, even if its support is empty. -/
noncomputable section
namespace ATG.Ordinary
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]
    (K : Type) [RCLike K] (S : I → Finset ι) (x : I → ℕ)

private abbrev branch (p : I) := label K (S p) (2^x p)

private theorem branch_entry (p : I) (z : Key (Raw.family (branch K S x)).axis) :
    (branch K S x p).scatter (fun _ a => Sigma.mk p a) z =
      if ∃ v : Fin (2^x p), ∀ i, z i = ⟨p, fun _ => v⟩ then 1 else 0 := by
  unfold Raw.scatter Raw.test
  split
  · next h =>
      obtain ⟨v,hv⟩ := h
      let a : Key (branch K S x p).axis := fun _ _ => v
      rw [sum_eq_single a]
      · have he : (branch K S x p).entry a = 1 := if_pos ⟨v,fun _ _ => rfl⟩
        rw [he,one_mul]
        exact prod_eq_one (fun i _ => if_pos (hv i))
      · intro y _ ne
        obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm ne)
        have neq : z i ≠ ⟨p,y i⟩ := by
          rw [hv]
          exact fun e => hi (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
        rw [prod_eq_zero (mem_univ i) (if_neg neq),mul_zero]
      · simp
  · next h =>
      apply sum_eq_zero
      intro y _
      rw [label_entry]
      split
      · next hy =>
          obtain ⟨v,hv⟩ := hy
          obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, z i = ⟨p,fun _ => v⟩ from fun hz => h ⟨v,hz⟩)
          have neq : z i ≠ ⟨p,y i⟩ := by
            have he : y i = (fun _ => v) := funext (hv i)
            rwa [he]
          rw [prod_eq_zero (mem_univ i) (if_neg neq),mul_zero]
      · rw [zero_mul]

variable [Nonempty ι]

private theorem sum_entry (z : Key (Raw.family (branch K S x)).axis) :
    (Raw.family (branch K S x)).entry z =
      if ∃ (p : I) (v : Fin (2^x p)), ∀ i, z i = ⟨p, fun _ => v⟩ then 1 else 0 := by
  rw [Raw.family_entry]
  split
  · next h =>
      obtain ⟨p,v,hv⟩ := h
      rw [sum_eq_single p]
      · rw [branch_entry,if_pos ⟨v,hv⟩]
      · intro q _ ne
        rw [branch_entry]
        apply if_neg
        rintro ⟨w,hw⟩
        obtain ⟨i⟩ := ‹Nonempty ι›
        exact ne (congrArg Sigma.fst ((hw i).symm.trans (hv i)))
      · simp
  · next h =>
      refine sum_eq_zero fun p _ => ?_
      rw [branch_entry]
      exact if_neg (fun hp => h ⟨p,hp⟩)


/-- Removing the trivial selector leaves one independently powered
diagonal for each branch of the supply. -/
theorem cls_supply :
    cls (Raw.ofData (castData K (supply S x 0))) = ∑ p, cls (label K (S p) 2)^(x p) := by
  trans cls (Raw.family (branch K S x))
  · apply cls_of_equiv (fun _ => Equiv.uniqueProd _ (Fin 1))
    intro u
    let z : Key (Raw.family (branch K S x)).axis := fun i => (u i).2
    have agree : (∃ (j : Fin (2^0)) (p : I) (v : Fin (2^x p)),
        ∀ i, u i = (j,⟨p,fun _ => v⟩)) ↔
        ∃ (p : I) (v : Fin (2^x p)), ∀ i, z i = ⟨p,fun _ => v⟩ := by
      constructor
      · rintro ⟨j,p,v,h⟩
        exact ⟨p,v,fun i => congrArg Prod.snd (h i)⟩
      · rintro ⟨p,v,h⟩
        exact ⟨0,p,v,fun i => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (h i)⟩
    change ((supply S x 0).entries u : K) = (Raw.family (branch K S x)).entry z
    rw [sum_entry]
    split
    · next h =>
        have he : (supply S x 0).entries u = 1 := if_pos (agree.mpr h)
        rw [he,Rat.cast_one]
    · next h =>
        have he : (supply S x 0).entries u = 0 := if_neg (mt agree.mp h)
        rw [he,Rat.cast_zero]
  · rw [cls_family]
    exact sum_congr rfl fun p _ => cls_label_pow K (S p) (x p)

#print axioms cls_supply
end ATG.Ordinary
