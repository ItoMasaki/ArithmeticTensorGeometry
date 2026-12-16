import GeoQuadProfile

/-! The perimeter of a four-cycle counts each nontrivial cut twice,
except for the alternating partition, which it counts four times. -/
namespace ATG.Geo
open Finset

/-- The four cycle edges, the full set and the supports of zero or one site. -/
def CycleSite (s : Finset (Fin 4)) : Prop :=
  s.card ≤ 1 ∨ s = {0,1} ∨ s = {1,2} ∨ s = {2,3} ∨ s = {3,0} ∨ s = univ

theorem cycle_perimeter (Q : Cuts (Fin 4)) :
    width Q.w {0,1} + width Q.w {1,2} + width Q.w {2,3} + width Q.w {3,0} =
      2 * width Q.w univ + 2 * quadMass Q {0,2} := by
  obtain ⟨tot,d01,d23,_,_,d03,d12⟩ := quad_profile Q (Equiv.refl _)
  simp only [Equiv.refl_apply] at tot d01 d23 d03 d12
  rw [pair_comm (3 : Fin 4) 0,d01,d12,d23,d03,tot]
  ring

/-- Preserving total width under domination forces equality on every
cycle edge if the original perimeter is twice the total width. -/
theorem cycle_width_eq {P Q : Cuts (Fin 4)}
    (total : width Q.w univ = width P.w univ)
    (dom : ∀ s, width Q.w s ≤ width P.w s)
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
    {s : Finset (Fin 4)} (hs : CycleSite s) : width Q.w s = width P.w s := by
  rcases hs with small|rfl|rfl|rfl|rfl|rfl
  · rcases Nat.eq_zero_or_pos s.card with h|h
    · simp [card_eq_zero.mp h]
    obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm small h)
    simp
  all_goals
    first
    | exact total
    | linarith only [cycle_perimeter Q,quadMass_nonneg Q {0,2},total,tight,
        dom {0,1},dom {1,2},dom {2,3},dom {3,0}]

#print axioms cycle_perimeter
#print axioms CycleSite
#print axioms cycle_width_eq
end ATG.Geo
