import GeoCompare
import GeoDense
import GeoLabels
import GeoSupply

/-! A monotone numerical evaluation on every based dyadic tensor.
Use the minimum number of height-zero cut blocks in any tensor
dominating the argument. Identity minors certify sharpness. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def covers (L : Finset ι) (X : Based ι) : Set ℕ :=
  {m | ∃ (Y : Based ι) (β : Type) (_ : Fintype β),
         X ≤ Y ∧ Nonempty (Blocks L Y.entries β) ∧ m = Fintype.card β}

def capacity (L : Finset ι) (X : Based ι) := sInf (covers L X)

theorem attained (L : Finset ι) (X : Based ι) : capacity L X ∈ covers L X := by
  obtain ⟨Y,β,inst,h,w⟩ := dense L X
  exact Nat.sInf_mem (show (covers L X).Nonempty from ⟨_,Y,β,inst,h,w,rfl⟩)

theorem monotone_capacity (L : Finset ι) : Monotone (capacity L) := by
  intro X Y h
  obtain ⟨Z,β,inst,rel,w,eq⟩ := attained L Y
  exact Nat.sInf_le (s := covers L X) ⟨Z,β,inst,h.trans rel,w,eq⟩

theorem sharp {L : Finset ι} {X : Based ι} {α : Type} [Fintype α] [DecidableEq α]
    (m : Minor L X.entries α) (w : Blocks L X.entries α) :
    capacity L X = Fintype.card α := by
  apply le_antisymm (Nat.sInf_le (s := covers L X) ⟨X,α,inferInstance,le_rfl,⟨w⟩,rfl⟩)
  obtain ⟨Z,β,inst,rel,⟨b⟩,eq⟩ := attained L X
  exact (compare m b rel).trans_eq eq.symm

variable {I : Type} [Fintype I] (L : Finset ι) (S : I → Finset ι)

theorem target_capacity [DecidableEq I] (t : I → ℕ) :
    capacity L (target S t) = 2^(∑ i, if Cross L (S i) then t i else 0) := by
  obtain ⟨α,_,_,card,⟨m⟩,⟨w⟩⟩ := label_blocks L S t
  exact (sharp (X := target S t) m w).trans card

theorem supply_capacity (hc : Cross L univ) (x : I → ℕ) (k : ℕ) :
    capacity L (supply S x k) = 2^k * ∑ i, 2^(if Cross L (S i) then x i else 0) := by
  obtain ⟨α,_,_,card,⟨m⟩,⟨w⟩⟩ := supply_blocks S L hc x k
  exact (sharp (X := supply S x k) m w).trans card

#print axioms monotone_capacity
#print axioms target_capacity
#print axioms supply_capacity
end ATG.Geo
