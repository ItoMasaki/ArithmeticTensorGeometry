import FluxCodes

/-! Two-terminal inequalities expressed directly in the coordinates
and incoming leg dimensions. The ambient words can have arbitrary shapes. -/
noncomputable section
namespace ATG.Flux
open ATG.Boundary ATG.Modular

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  (A : L → Type) (B : R → Type)
  [∀ j, Fintype (A j)] [∀ j, Fintype (B j)] [∀ j, Nonempty (A j)] [∀ j, Nonempty (B j)]
  (s : L → Bool → Bool) (t : R → Bool → Bool)
  (M : Matrix ((j : L) → A j) ((j : R) → B j) ℤ)
  (ab : Function.Bijective
    (fun p : {p : ((j : L) → A j) × ((j : R) → B j) // M p.1 p.2 ≠ 0} =>
      (reading A s true p.val.1,reading B t true p.val.2)))
  (cd : Function.Bijective
    (fun p : {p : ((j : L) → A j) × ((j : R) → B j) // M p.1 p.2 ≠ 0} =>
      (reading A s false p.val.1,reading B t false p.val.2)))
  (unit : ∀ x y, M x y ≠ 0 → M x y = 1 ∨ M x y = -1)

def from_readings : Code where
  X := (j : L) → A j
  Y := (j : R) → B j
  A := Incoming A s true
  B := Incoming B t true
  C := Incoming A s false
  D := Incoming B t false
  M := M
  a := reading A s true
  b := reading B t true
  c := reading A s false
  d := reading B t false
  ab := ab
  cd := cd
  unit := unit

include ab cd unit

theorem two_terminal_flux {u v : ℝ} (uv : v ≤ u)
    (Z : Matrix ((j : L) → A j) ((j : R) → B j) ℝ)
    (error : ∀ x y, |(M x y : ℝ) - Z x y| ≤ (1/2:ℝ)/
      (Fintype.card (Incoming A s true) * (Fintype.card (Incoming B t true) : ℝ))) :
    two_flux A B s t u v ≤ logRank (u-v) Z.rank := by
  rw [two_flux_eq A B s t M ab cd]
  apply (from_readings A B s t M ab cd unit).ordinary (sub_nonneg.mpr uv) Z
  simpa only [Code.size,from_readings,Nat.cast_mul] using error

theorem two_terminal_grid_flux {u v : ℝ} (uv : v ≤ u)
    {base b q : ℕ} (hb : 2 ≤ base) (hq : 1 ≤ q)
    (Z H : Matrix ((j : L) → A j) ((j : R) → B j) ℤ)
    (error : ∀ x y, |(M x y : ℝ) - Radix.perturbed base Z H b q x y| ≤ (1/4:ℝ)/
      (Fintype.card (Incoming A s true) * (Fintype.card (Incoming B t true) : ℝ))) :
    two_flux A B s t u v ≤ logRank (u-v) (Radix.scaled base Z b).rank + Code.toll (u-v) b := by
  rw [two_flux_eq A B s t M ab cd]
  apply (from_readings A B s t M ab cd unit).grid (sub_nonneg.mpr uv) hb Z H hq
  simpa only [Code.size,from_readings,Nat.cast_mul] using error

#print axioms two_terminal_flux
#print axioms two_terminal_grid_flux
end ATG.Flux
