import GeoRegionIndex
import GeoRegionChord

/-! An interval of excess ratios and two lower bounds for the required
mass. A certificate may use a different distribution on each interval
and for each choice of a lightest balanced cut. -/
noncomputable section
namespace ATG.Geo
open ATG.Partition Finset

structure RegionChord where
  l : ℝ
  h : ℝ
  L : ℝ
  H : ℝ
  low : 0 ≤ l
  order : l ≤ h
  high : h ≤ 1
  left : 0 ≤ L
  right : 0 ≤ H
  left_sq : L ^ 2 ≤ 8*l*(1-l)
  right_sq : H ^ 2 ≤ 8*h*(1-h)

def CoversRatios {D : Type} (σ : D → RegionChord) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∃ i, (σ i).l ≤ r ∧ r ≤ (σ i).h

/-- The same lower surplus d is available per unit of singleton
mass and per four units supplied by the common balanced weight. -/
def RegionRows (s : RegionChord) (z : Fin 3) (r : ↥cuts → ℝ) : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧
    (d ≤ r cut0 ∧ d ≤ r cut1 ∧ d ≤ r cut2 ∧ d ≤ r cut3) ∧
    4*d ≤ r cut01 + r cut02 + r cut03 ∧
    0 ≤ (1-s.l)*r (orderCuts z).1 + s.l*r (orderCuts z).2.1 + s.L*d ∧
    0 ≤ (1-s.h)*r (orderCuts z).1 + s.h*r (orderCuts z).2.1 + s.H*d

def RegionCover {I D : Type} [Fintype I] (σ : D → RegionChord)
    (A : ↥cuts → I → ℝ) (b : ℝ) : Prop :=
  ∀ z i, ∃ p ∈ stdSimplex ℝ I, RegionRows (σ i) z (fun j => rowSurplus A p j - b)

theorem RegionCover.of_rows {I D : Type} [Fintype I] {σ : D → RegionChord}
    {A : ↥cuts → I → ℝ} {b : ℝ} {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I)
    (rows : ∀ j, b ≤ rowSurplus A p j) : RegionCover σ A b := by
  intro z i
  have nn (j) := sub_nonneg.mpr (rows j)
  refine ⟨p,hp,0,le_rfl,⟨nn _,nn _,nn _,nn _⟩,?_,?_,?_⟩
  · rw [mul_zero]
    exact add_nonneg (add_nonneg (nn _) (nn _)) (nn _)
  · rw [mul_zero,add_zero]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ((σ i).order.trans (σ i).high)) (nn _))
      (mul_nonneg (σ i).low (nn _))
  · rw [mul_zero,add_zero]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (σ i).high) (nn _))
      (mul_nonneg ((σ i).low.trans (σ i).order) (nn _))

#print axioms RegionCover.of_rows
end ATG.Geo
