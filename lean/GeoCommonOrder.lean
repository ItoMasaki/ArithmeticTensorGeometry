import GeoCommon
import GeoSupplyCover

/-! Extend the prescribed prices to all based dyadic tensors. Every
tensor lies below some supply, so the upper prices form a nonempty
set and provide a finite bound for every lower price. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision

variable {ι : Type} [Fintype ι] [DecidableEq ι] (W : Finset ι → ℝ)

def lowerPrices (X : Based ι) : Set ℝ :=
  {r | r = 0 ∨ ∃ Y, Prescribed W Y r ∧ Y ≤ X}

def upperPrices (X : Based ι) : Set ℝ :=
  {r | ∃ Y, Prescribed W Y r ∧ X ≤ Y}

def commonLower (X : Based ι) : ℝ := sSup (lowerPrices W X)
def commonUpper (X : Based ι) : ℝ := sInf (upperPrices W X)

theorem lowerPrices_nonempty (X : Based ι) : (lowerPrices W X).Nonempty :=
  ⟨0,Or.inl rfl⟩

theorem upperPrices_nonempty [Nonempty ι] (X : Based ι) : (upperPrices W X).Nonempty := by
  obtain ⟨I,fin,ne,S,x,k,rel⟩ := supply_cover X
  exact ⟨_,_,.branches S x k,rel⟩

namespace OrderedPrices
variable [Nonempty ι] {W} (h : OrderedPrices W)
include h

omit [Nonempty ι] in
theorem upper_bdd (X : Based ι) : BddBelow (upperPrices W X) := by
  refine ⟨0,?_⟩
  rintro r ⟨Y,p,_⟩
  exact h.nonneg p

theorem lower_bdd (X : Based ι) : BddAbove (lowerPrices W X) := by
  obtain ⟨s,Z,q,le⟩ := upperPrices_nonempty W X
  refine ⟨s,?_⟩
  rintro r (rfl|⟨Y,p,rel⟩)
  · exact h.nonneg q
  · exact h.compare p q (rel.trans le)

theorem lower_flat : CommonFlat W (commonLower W) where
  mono := by
    intro X Y le
    apply csSup_le (lowerPrices_nonempty W X)
    rintro r (rfl|⟨Z,p,rel⟩)
    · exact le_csSup (h.lower_bdd Y) (Or.inl rfl)
    · exact le_csSup (h.lower_bdd Y) (Or.inr ⟨Z,p,rel.trans le⟩)
  nonneg X := le_csSup (h.lower_bdd X) (Or.inl rfl)
  exact_price := by
    intro X r p
    refine le_antisymm (csSup_le (lowerPrices_nonempty W X) ?_)
      (le_csSup (h.lower_bdd X) (Or.inr ⟨X,p,le_rfl⟩))
    rintro s (rfl|⟨Y,q,le⟩)
    · exact h.nonneg p
    · exact h.compare q p le

theorem upper_flat : CommonFlat W (commonUpper W) where
  mono := by
    intro X Y le
    apply le_csInf (upperPrices_nonempty W Y)
    rintro r ⟨Z,p,rel⟩
    exact csInf_le (h.upper_bdd X) ⟨Z,p,le.trans rel⟩
  nonneg := by
    intro X
    apply le_csInf (upperPrices_nonempty W X)
    rintro r ⟨Y,p,_⟩
    exact h.nonneg p
  exact_price := by
    intro X r p
    refine le_antisymm (csInf_le (h.upper_bdd X) ⟨X,p,le_rfl⟩)
      (le_csInf (upperPrices_nonempty W X) ?_)
    rintro s ⟨Y,q,le⟩
    exact h.compare p q le

theorem least : IsLeast {H | CommonFlat W H} (commonLower W) := by
  refine ⟨h.lower_flat,?_⟩
  intro H hH X
  change CommonFlat W H at hH
  apply csSup_le (lowerPrices_nonempty W X)
  rintro r (rfl|⟨Y,p,rel⟩)
  · exact hH.nonneg X
  · exact (hH.exact_price p).symm.trans_le (hH.mono rel)

theorem greatest : IsGreatest {H | CommonFlat W H} (commonUpper W) := by
  refine ⟨h.upper_flat,?_⟩
  intro H hH X
  change CommonFlat W H at hH
  apply le_csInf (upperPrices_nonempty W X)
  rintro r ⟨Y,p,rel⟩
  exact (hH.mono rel).trans_eq (hH.exact_price p)

end OrderedPrices

theorem common_flat_iff [Nonempty ι] :
    (∃ H, CommonFlat W H) ↔ OrderedPrices W :=
  ⟨fun ⟨_,h⟩ => h.ordered,fun h => ⟨_,h.lower_flat⟩⟩

#print axioms OrderedPrices.least
#print axioms OrderedPrices.greatest
#print axioms common_flat_iff
end ATG.Geo
