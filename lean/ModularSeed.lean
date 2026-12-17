import GeoRateSpectral
import ModularDiagonal
import ModularPointCut

/-! With just two sites the only active label is the full one.
This supplies the initial grid without using any flat hypothesis. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Finset

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pair_diagonal_law (P : ModularPoint ι) (pair : Fintype.card ι = 2)
    {p : ι → E} (inj : Function.Injective p) (a : MenuLabel ι) :
    P.Φ (diag (fullMenu _ a) 1) =
      (2:ℝ)^(menuWidth p a / hilbertWidth univ univ_nonempty p) := by
  have full : a = fullLabel ι := by
    apply Subtype.ext
    exact eq_of_subset_of_card_le (subset_univ _) (by
      change (univ : Finset ι).card ≤ a.val.card
      rw [card_univ,pair]
      exact a.property)
  rw [full,← fullLabel_width,div_self (menuWidth_pos inj _).ne',Real.rpow_one]
  exact P.diag_univ

theorem gridPoint_zero : GridPoint 0 := by
  obtain ⟨P⟩ := point_nonempty (GridSite 0)
  exact ⟨P,pair_diagonal_law P (by simp [GridSite,Fintype.card_fun]) (grid_injective 0)⟩

#print axioms pair_diagonal_law
#print axioms gridPoint_zero
end ATG.Geo
