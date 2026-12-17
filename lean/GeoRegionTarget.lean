import GeoRegionBound
import GeoRegionDistance

/-! Joint price estimates over the outer region determined by the
three Euclidean product inequalities. Pair widths suffice. No choice
of a preferred embedding or of a unique cut representation is needed. -/
namespace ATG.Geo
open ATG.Partition ATG.ModOrder ATG.Precision Finset

/-- Only the constraint with the lightest balanced direction is needed. -/
def RegionAdmissible (P : Cuts (Fin 4)) : Prop :=
  let f := fun j : ↥cuts => quadMass P j.val
  ∀ z, f (orderCuts z).2.2 ≤ f (orderCuts z).1 →
    f (orderCuts z).2.2 ≤ f (orderCuts z).2.1 →
    8 * (f (orderCuts z).1 - f (orderCuts z).2.2) *
      (f (orderCuts z).2.1 - f (orderCuts z).2.2) ≤
      (f cut0 + f cut1 + f cut2 + f cut3 + 4*f (orderCuts z).2.2)^2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem region_of_pairs (P : Cuts (Fin 4)) (y : Fin 4 → E)
    (pairs : ∀ i j, width P.w {i,j} = dist (y i) (y j)) : RegionAdmissible P := by
  intro z _ _
  obtain ⟨a,b,c⟩ := region_order z
  simp only [a,b,c]
  exact region_product P y pairs (regionPerm z)

private theorem mass_sum (P : Cuts (Fin 4)) :
    ∑ j : ↥cuts, quadMass P j.val = width P.w univ := by
  rw [seven_sum]
  exact (quad_profile P (Equiv.refl _)).total.symm

variable {D B I : Type} [Fintype B] [Fintype I] [Nonempty I]
    {σ : D → RegionChord} {T : B → Finset (Fin 4)} {t : B → ℕ}
    {S : I → Finset (Fin 4)} {x : I → ℕ} {k : ℕ} {b : ℝ}

theorem four_region_bound {P : Cuts (Fin 4)} (adm : RegionAdmissible P)
    (cover : CoversRatios σ) (cert : RegionCover σ (cutPayoff cuts T t S x k) b) :
    width P.w univ * b ≤ P.quoteSupply S x k - ∑ a, (t a : ℝ) * width P.w (T a) := by
  let f := fun j : ↥cuts => quadMass P j.val
  obtain ⟨z,ca,cb⟩ := lightest_cut f
  obtain ⟨i,works⟩ := region_select cover f (fun j => quadMass_nonneg P j.val)
    z ca cb (adm z ca cb)
  obtain ⟨p,hp,rows⟩ := cert z i
  have good := works _ rows
  simp only [f,mul_sub,sum_sub_distrib,← sum_mul,mass_sum] at good
  exact (sub_nonneg.mp good).trans (four_weighted_surplus P hp)

/-- A common subdivision works for every comparison. The certificates
themselves can depend on the comparison and the region. -/
theorem four_region_target [DecidableEq I] {P : Cuts (Fin 4)} (adm : RegionAdmissible P)
    (cover : CoversRatios σ) (S : I → Finset (Fin 4))
    (test : ∀ t x k, target S t ≤ supply S x k →
      RegionCover σ (cutPayoff cuts S t S x k) 0) : P.TargetTest S := by
  intro t x k rel
  have h := four_region_bound adm cover (test t x k rel)
  rwa [mul_zero,sub_nonneg] at h

theorem four_hilbert_region_bound (y : Fin 4 → E)
    (ht : ∀ a, (T a).Nonempty) (hs : ∀ i, (S i).Nonempty)
    (cover : CoversRatios σ) (cert : RegionCover σ (cutPayoff cuts T t S x k) b) :
    ∑ a, (t a : ℝ) * hilbertWidth (T a) (ht a) y + hilbertWidth univ univ_nonempty y * b ≤
      sumPrice (fun i => hilbertWidth (S i) (hs i) y) x (hilbertWidth univ univ_nonempty y) +
        (k : ℝ) * hilbertWidth univ univ_nonempty y := by
  obtain ⟨P,w,pairs⟩ := hilbert_cuts y
  simp only [← w]
  rw [add_comm]
  exact le_sub_iff_add_le.mp (four_region_bound (region_of_pairs P y pairs) cover cert)

#print axioms region_of_pairs
#print axioms four_region_bound
#print axioms four_region_target
#print axioms four_hilbert_region_bound
end ATG.Geo
