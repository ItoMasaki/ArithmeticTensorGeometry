import GeoQuadProfile
import GeoJointData

/-! A probability on canonical cuts gives a cut measure of scale one.
Conversely, folding complementary cuts and normalizing by the full
width recovers a probability representing every support at once. -/
noncomputable section
namespace ATG.Geo
open ATG.Partition Finset
open scoped Classical

def jointWidth (D : Finset (Finset (Fin 4))) (q : ↥D → ℝ) (s : Finset (Fin 4)) : ℝ :=
  ∑ j : ↥D, if Cross j.val s then q j else 0

private theorem all_cross {D : Finset (Finset (Fin 4))} (sub : D ⊆ cuts)
    (q : ↥D → ℝ) : jointWidth D q univ = ∑ j, q j := by
  refine sum_congr rfl fun j _ => ?_
  exact if_pos ((classify _).mpr (.inl (sub j.property)))

/-- Extend a distribution by zero away from the selected directions. -/
theorem realize_joint {D : Finset (Finset (Fin 4))} (sub : D ⊆ cuts)
    {q : ↥D → ℝ} (hq : q ∈ stdSimplex ℝ (↥D)) :
    ∃ P : Cuts (Fin 4), width P.w univ = 1 ∧ (∀ s, width P.w s = jointWidth D q s) ∧
      ∀ M, 0 < P.w M → M ∈ D := by
  let P : Cuts (Fin 4) := {
    w := fun M => if h : M ∈ D then q ⟨M,h⟩ else 0
    nn := fun M => by split <;> simp [hq.1]
    proper := fun M no => dif_neg (fun h => no ((classify _).mpr (.inl (sub h)))) }
  have off (M) (h : M ∉ D) : P.w M = 0 := dif_neg h
  have eq (s) : width P.w s = jointWidth D q s := by
    let f (M) := if Cross M s then P.w M else 0
    calc
      _ = ∑ M ∈ D, f M := (sum_subset (subset_univ D)
        (fun M _ h => by simp [f,off M h])).symm
      _ = _ := by
        rw [← sum_attach D f]
        refine sum_congr rfl fun M _ => ?_
        simp [f,P,M.property]
  refine ⟨P,by rw [eq,all_cross sub,hq.2],eq,fun M pos => ?_⟩
  exact by_contra fun h => pos.ne (off M h).symm

/-- All seven canonical directions suffice at every positive scale. -/
theorem normalize_joint (P : Cuts (Fin 4)) (hp : 0 < width P.w univ) :
    ∃ q ∈ stdSimplex ℝ (↥cuts), ∀ s, width P.w s = width P.w univ * jointWidth cuts q s := by
  let q (j : ↥cuts) := quadMass P j.val / width P.w univ
  have eq (s) : width P.w s = width P.w univ * jointWidth cuts q s := by
    let f (L) := if Cross L s then quadMass P L else 0
    calc
      _ = ∑ L ∈ cuts, f L := by simpa [f] using quad_width P (Equiv.refl _) s
      _ = _ := by
        rw [← sum_attach cuts f,jointWidth,mul_sum]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : Cross j.val s <;> simp [f,q,h,mul_div_cancel₀ _ hp.ne']
  have total := eq univ
  rw [all_cross (Subset.refl cuts)] at total
  refine ⟨q,⟨fun j => div_nonneg (quadMass_nonneg P _) hp.le,?_⟩,eq⟩
  exact mul_left_cancel₀ hp.ne' (total.symm.trans (mul_one _).symm)

#print axioms realize_joint
#print axioms normalize_joint
end ATG.Geo
