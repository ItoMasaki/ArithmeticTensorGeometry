import GeoCut

/-! Choose the smaller side of a proper cut. In a two-against-two tie
choose the side containing site zero. -/
namespace ATG.Partition
open ATG.Geo Finset

def cuts : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0,1}, {0,2}, {0,3}}

theorem cuts_card : cuts.card = 7 := by decide

theorem balanced_card : (cuts.filter fun L => L.card = 2).card = 3 := by decide

theorem mem_cuts_iff (L : Finset (Fin 4)) :
    L ∈ cuts ↔ L.card = 1 ∨ (L.card = 2 ∧ 0 ∈ L) := by
  revert L
  decide

theorem classify (L : Finset (Fin 4)) :
    Cross L univ ↔ L ∈ cuts ∨ Lᶜ ∈ cuts := by
  unfold Cross
  revert L
  decide

theorem no_complement {L : Finset (Fin 4)} (h : L ∈ cuts) : Lᶜ ∉ cuts := by
  revert L
  decide

#print axioms cuts_card
#print axioms balanced_card
#print axioms mem_cuts_iff
#print axioms classify
#print axioms no_complement
end ATG.Partition
