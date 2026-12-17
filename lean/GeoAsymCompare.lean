import GeoAsymTarget
import GeoFourCounterexample
import LiftSelector

/-! Enlarging branch alphabets restricts back to the original supply by
local coordinate selection. Thus every componentwise enlargement of the
Clifford menu still admits its modular comparison. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Lift

section
variable {I ι : Type} [Fintype I] [DecidableEq ι]
    {S : I → Finset ι} {c d : I → ℕ} {k : ℕ}

private def resize (e : ∀ p, Fin (2^c p) → Fin (2^d p)) (i : ι)
    (u : SupplyAxis S c k i) : SupplyAxis S d k i :=
  (u.1, ⟨u.2.1, fun h => e u.2.1 (u.2.2 h)⟩)

omit [Fintype I] [DecidableEq ι] in
private theorem resize_uniform (e : ∀ p, Fin (2^c p) → Fin (2^d p))
    {y : Key (SupplyAxis S c k)} (hy : UniformWord S c k y) :
    UniformWord S d k (fun i => resize e i (y i)) := by
  obtain ⟨j,p,v,eq⟩ := hy
  exact ⟨j,p,e p v,fun i => congrArg (resize (S := S) (k := k) e i) (eq i)⟩

theorem supply_bits_mono [Fintype ι] (S : I → Finset ι) (c d : I → ℕ) (k : ℕ)
    (h : ∀ p, c p ≤ d p) : supply S c k ≤ supply S d k := by
  classical
  let e (p : I) : Fin (2^c p) → Fin (2^d p) :=
    Fin.castLE (Nat.pow_le_pow_right (by decide) (h p))
  let f (p : I) : Fin (2^d p) → Fin (2^c p) := Function.invFun (e p)
  have left (p : I) : Function.LeftInverse (f p) (e p) :=
    Function.leftInverse_invFun
      (by intro u v he; exact Fin.ext (congrArg (@Fin.val (2^d p)) he))
  apply Rel.reindex (supply S d k).dyadic (resize (S := S) (k := k) e)
  intro y
  rw [supply_entry,supply_entry]
  apply if_congr _ rfl rfl
  refine ⟨resize_uniform e,fun hy => ?_⟩
  have back := resize_uniform f hy
  simpa only [resize,left _ _,Sigma.eta,Prod.mk.eta] using back

end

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

#print axioms supply_bits_mono
#print axioms asym_supply_mono
#print axioms asym_clifford_comparison
end ATG.Geo
