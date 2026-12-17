import GeoRateCriterion
import GeoRateGrid
import GeoRateWidthMap
import PrecisionRateZero
import PrecisionRateAdjoinLabels

/-! One sequence of grids suffices for all finite real inner-product
placements. The grid selector charge may be much larger than that of
the subconfiguration. Only zero-selector comparisons are transported. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Finset Filter

variable {ι κ E F : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype κ] [DecidableEq κ] [Nontrivial κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Restrict a good canonical menu to an isometric subconfiguration.
Its new selector price is its own full width. -/
theorem sparse_subconfiguration (p : ι → E) (q : κ → F) (e : ι ↪ κ)
    (inj : Function.Injective q) (hd : ∀ i j, dist (p i) (p j) = dist (q (e i)) (q (e j)))
    (test : SparseTest (fullMenu κ) (menuWidth q) (hilbertWidth univ univ_nonempty q)) :
    SparseTest (fullMenu ι) (menuWidth p) (hilbertWidth univ univ_nonempty p) := by
  let f : MenuLabel ι → MenuLabel κ :=
    fun a => ⟨a.val.map e,by rw [card_map]; exact a.property⟩
  have eq : menuWidth p = menuWidth q ∘ f := by
    funext a
    exact hilbertWidth_map _ (fullMenu_nonempty ι a) p q e hd
  have hw := menuWidth_pos inj
  have hp : 0 < hilbertWidth univ univ_nonempty q := hw (fullLabel κ)
  have valid := ((sparseTest_iff_logTest (h := fullLabel κ) (S := fullMenu κ)
    hw hp rfl rfl).mp test).rate hw hp
  have price := (valid.pullback hw f).zero (fun i => hw (f i)) hp
  have pos (a : MenuLabel ι) : 0 < menuWidth p a := by rw [eq]; exact hw _
  have low : ZeroSelectorBound (fullMenu ι) (menuWidth p)
      (hilbertWidth univ univ_nonempty q * bits (Fintype.card (MenuLabel ι))) := by
    intro t x rel
    rw [eq]
    exact price t x (adjoin_sites e rel)
  exact low.sparse pos (pos (fullLabel ι))

def GridSparse (m : ℕ) : Prop :=
  SparseTest (fullMenu (GridSite m)) (menuWidth (gridPlacement m))
    (hilbertWidth univ univ_nonempty (gridPlacement m))

def UniversalRate : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A], HilbertMenuRate A

theorem rate_of_grids (tests : ∃ᶠ m in atTop, GridSparse m) : UniversalRate := by
  intro A _ _ _
  apply (hilbertMenuRate_iff_sparse A).mpr
  intro d _ z hz
  obtain ⟨m,test,e,hd⟩ := (tests.and_eventually (eventually_grid_embedding z hz)).exists
  exact sparse_subconfiguration _ _ e (grid_injective m) hd test

theorem UniversalRate.grid (rate : UniversalRate) (m : ℕ) : GridSparse m := by
  have hw := menuWidth_pos (grid_injective m)
  have hp : 0 < hilbertWidth univ univ_nonempty (gridPlacement m) := hw (fullLabel _)
  exact (rate (GridSite m) (MenuLabel _) (fullMenu _) (fullMenu_nonempty _)
    _ (gridPlacement m) hw hp).sparse hw hp

theorem universalRate_iff_grids : UniversalRate ↔ ∃ᶠ m in atTop, GridSparse m :=
  ⟨fun rate => (Eventually.of_forall rate.grid).frequently,rate_of_grids⟩

theorem universalRate_iff_every_grid : UniversalRate ↔ ∀ m, GridSparse m :=
  ⟨fun rate => rate.grid,fun h => rate_of_grids (Eventually.of_forall h).frequently⟩

/-- In particular, one cannot have sporadically bad grids. -/
theorem not_universalRate_iff_grids :
    ¬ UniversalRate ↔ ∀ᶠ m in atTop, ¬ GridSparse m := by
  rw [universalRate_iff_grids,not_frequently]

#print axioms sparse_subconfiguration
#print axioms rate_of_grids
#print axioms UniversalRate.grid
#print axioms universalRate_iff_grids
#print axioms universalRate_iff_every_grid
#print axioms not_universalRate_iff_grids
end ATG.Geo
