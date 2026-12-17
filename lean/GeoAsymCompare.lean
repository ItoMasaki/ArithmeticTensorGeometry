import GeoAsymTarget
import GeoFourCounterexample
import GeoSupplyMono

/-! Enlarging branch alphabets restricts back to the original supply by
local coordinate selection. Thus every componentwise enlargement of the
Clifford menu still admits its modular comparison. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Lift

theorem asym_supply_mono (c d : Fin 4 → ℕ) (k : ℕ) (h : ∀ i, c i ≤ d i) :
    supply Clifford.S (asymBits c) k ≤ supply Clifford.S (asymBits d) k := by
  apply supply_bits_mono
  intro p
  fin_cases p <;> simp [asymBits,h]

theorem asym_clifford_comparison (d : Fin 4 → ℕ) (hd : ∀ i, 1034 ≤ d i) :
    target Clifford.S (diagonalBits 9 512) ≤ supply Clifford.S (asymBits d) 1 := by
  have t : diagonalBits 9 512 = Clifford.t := by funext p; fin_cases p <;> rfl
  have x : asymBits (fun _ => 1034) = Clifford.x := by funext p; fin_cases p <;> rfl
  rw [t]
  refine Clifford.square_comparison.trans ?_
  rw [← x]
  exact asym_supply_mono _ _ _ hd

#print axioms asym_supply_mono
#print axioms asym_clifford_comparison
end ATG.Geo
