import PartitionBase
import GeoLabels
import GeoPower
import Mathlib.Data.Matrix.Rank

/-! Exact rank on one fixed cut. The minor argument requires every
summand to use that cut. The upper bound also applies when the cut
may vary from term to term. -/
namespace ATG.Partition
open ATG.ModOrder ATG.Geo ATG.Precision Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    {L : Finset ι} {X : Tensor A} {J α : Type} [Fintype J] [Fintype α] [DecidableEq α]

def fixedCounts (L : Finset ι) (X : Tensor A) : Set ℕ :=
  {r | ∃ (J : Type) (_ : Fintype J), HasPartition X (fun _ : J => L) ∧ Fintype.card J = r}

theorem fixed_subset (L : Finset ι) (X : Tensor A) : fixedCounts L X ⊆ counts X := by
  rintro r ⟨J,inst,h,eq⟩
  exact ⟨J,inst,fun _ => L,h,eq⟩

theorem fixed_lower (hc : Cross L univ) (m : Minor L X α)
    (h : HasPartition X (fun _ : J => L)) : Fintype.card α ≤ Fintype.card J := by
  obtain ⟨f,g,eq⟩ := (fixed_iff hc).mp h
  let P : Matrix α J ℚ := Matrix.of fun a j => f j (m.row a)
  let Q : Matrix J α ℚ := Matrix.of fun j b => g j (m.col b)
  have id : P * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply,Matrix.one_apply,← m.entry,eq]
    rfl
  have bound := (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)
  rwa [id,Matrix.rank_one] at bound

theorem fixed_upper (hc : Cross L univ) (w : Blocks L X J) :
    HasPartition X (fun _ : J => L) :=
  (fixed_iff hc).mpr ⟨fun j x => w.left x j,fun j y => w.right y j,w.entry⟩

theorem target_fixed {I : Type} [Fintype I] [DecidableEq I]
    (hc : Cross L univ) (S : I → Finset ι) (t : I → ℕ) (n : ℕ) :
    IsLeast (fixedCounts L (power (target S t).entries n))
      ((2 ^ (∑ j, if Cross L (S j) then t j else 0)) ^ n) := by
  obtain ⟨β,_,_,card,⟨m⟩,⟨w⟩⟩ := label_blocks L S t
  have size : Fintype.card (Fin n → β) = (2 ^ (∑ j, if Cross L (S j) then t j else 0)) ^ n :=
    by rw [Fintype.card_fun,Fintype.card_fin,card]
  refine ⟨⟨Fin n → β,inferInstance,fixed_upper hc (w.words n),size⟩,?_⟩
  rintro r ⟨J,inst,h,rfl⟩
  exact size.symm.le.trans (fixed_lower hc (m.words n) h)

#print axioms fixed_subset
#print axioms fixed_lower
#print axioms fixed_upper
#print axioms target_fixed
end ATG.Partition
