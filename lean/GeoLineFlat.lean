import GeoSumTest
import GeoTarget

/-! One evaluation for all label families on a fixed line. Both
comparison theorems allow different families on the two sides, so
the infimum can use supplies of every arity at once. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [DecidableEq I] [Nonempty I] (z : ι → ℝ)

def lineOffers (X : Based ι) : Set ℝ :=
  {r | r = (line z).value X ∨
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (U : J → Finset ι) (x : J → ℕ) (k : ℕ),
      X ≤ supply U x k ∧ r = (line z).quoteSupply U x k}

def lineValue (X : Based ι) : ℝ := sInf (lineOffers z X)

variable {z}

omit [Nonempty ι] in
private theorem bounded (hp : 0 < width (line z).w univ) (X : Based ι) :
    BddBelow (lineOffers z X) := by
  refine ⟨0,fun r h => ?_⟩
  rcases h with rfl|⟨J,fin,ne,U,x,k,_,rfl⟩
  · exact (line z).nonnegative X
  · exact Cuts.quote_nonneg hp x k

theorem line_mono (hp : 0 < width (line z).w univ) : Monotone (lineValue z) := by
  intro X Y h
  have lo {r : ℝ} (hr : r ∈ lineOffers z X) := csInf_le (bounded hp X) hr
  apply le_csInf (show (lineOffers z Y).Nonempty from ⟨_,Or.inl rfl⟩)
  rintro r (rfl|⟨J,fin,ne,U,x,k,rel,rfl⟩)
  · exact (lo (r := (line z).value X) (Or.inl rfl)).trans ((line z).mono h)
  · exact lo (Or.inr ⟨J,fin,ne,U,x,k,h.trans rel,rfl⟩)

omit [Nonempty I] in
theorem lineValue_target (hp : 0 < width (line z).w univ) (S : I → Finset ι)
    (hs : ∀ i, (S i).Nonempty) (t : I → ℕ) :
    lineValue z (target S t) = ∑ i, (t i : ℝ) * width (line z).w (S i) := by
  rw [← (line z).labels_value S t]
  refine le_antisymm (csInf_le (bounded hp _) (Or.inl rfl))
    (le_csInf (show (lineOffers z (target S t)).Nonempty from ⟨_,Or.inl rfl⟩) ?_)
  rintro r (rfl|⟨J,fin,ne,U,x,k,rel,rfl⟩)
  · exact le_rfl
  · obtain ⟨a,b,ha,hb,o⟩ := line_oriented z S hs
    rw [Cuts.labels_value]
    exact target_quote hp ha hb o rel

theorem lineValue_supply (hp : 0 < width (line z).w univ) (S : I → Finset ι)
    (hs : ∀ i, (S i).Nonempty) (x : I → ℕ) (k : ℕ) :
    lineValue z (supply S x k) = (line z).quoteSupply S x k := by
  refine le_antisymm (csInf_le (bounded hp _)
    (Or.inr ⟨I,inferInstance,inferInstance,S,x,k,le_rfl,rfl⟩))
    (le_csInf (show (lineOffers z (supply S x k)).Nonempty from ⟨_,Or.inl rfl⟩) ?_)
  rintro r (rfl|⟨J,fin,ne,U,y,j,rel,rfl⟩)
  · rw [Cuts.supply_value]
    exact add_le_add ((line z).branch_lower S x hp) le_rfl
  · exact supply_quote hp (line_menu z S hs) rel

/-- The evaluation itself depends only on the placement, including
when a different family is used in another comparison. -/
def lineFlat (hp : 0 < width (line z).w univ) (S : I → Finset ι)
    (hs : ∀ i, (S i).Nonempty) :
    Flat S (fun i => width (line z).w (S i)) (width (line z).w univ) where
  H := lineValue z
  mono := line_mono hp
  scale := width (line z).w univ
  nonneg := hp.le
  on_target := lineValue_target hp S hs
  on_supply := lineValue_supply hp S hs

#print axioms line_mono
#print axioms lineValue_target
#print axioms lineValue_supply
#print axioms lineFlat
end ATG.Geo
