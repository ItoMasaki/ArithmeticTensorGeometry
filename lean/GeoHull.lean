import GeoGeometry

/-! Convex hull invariance of Gaussian width. The two placements
may be indexed by different types and may have repeated sites. -/
noncomputable section
namespace ATG.Geo
open Finset MeasureTheory
open scoped InnerProductSpace

variable {ι κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Finset ι} {t : Finset κ} (hs : s.Nonempty) (ht : t.Nonempty)
    (p : ι → E) (q : κ → E)

theorem support_hull_mono (inc : convexHull ℝ (p '' (s : Set ι)) ⊆ convexHull ℝ (q '' (t : Set κ)))
    (z : E) : support p s hs z ≤ support q t ht z := by
  have lin : IsLinearMap ℝ (fun v : E => ⟪z,v⟫_ℝ) :=
    ⟨inner_add_right z, fun a v => real_inner_smul_right z v a⟩
  have bound : convexHull ℝ (q '' (t : Set κ)) ⊆ {v : E | ⟪z,v⟫_ℝ ≤ support q t ht z} := by
    refine convexHull_min ?_ (convex_halfSpace_le lin _)
    rintro _ ⟨i,hi,rfl⟩
    exact le_sup' (fun j => ⟪z,q j⟫_ℝ) (show i ∈ t from hi)
  refine sup'_le _ _ fun i hi => ?_
  exact bound (inc (subset_convexHull ℝ _ (Set.mem_image_of_mem p hi)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_hull_mono (inc : convexHull ℝ (p '' (s : Set ι)) ⊆ convexHull ℝ (q '' (t : Set κ))) :
    gaussianWidth s hs p ≤ gaussianWidth t ht q := by
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ (support_hull_mono hs ht p q inc))
    (Real.sqrt_nonneg _)
  · exact integrable_support _ s hs normal_integrable p
  · exact integrable_support _ t ht normal_integrable q

theorem gaussian_hull_eq (eq : convexHull ℝ (p '' (s : Set ι)) = convexHull ℝ (q '' (t : Set κ))) :
    gaussianWidth s hs p = gaussianWidth t ht q :=
  le_antisymm (gaussian_hull_mono hs ht p q eq.le) (gaussian_hull_mono ht hs q p eq.ge)

variable [DecidableEq ι]

theorem gaussian_hull_insert (i : ι) (hi : p i ∈ convexHull ℝ (p '' (s : Set ι))) :
    gaussianWidth (insert i s) (insert_nonempty _ _) p = gaussianWidth s hs p := by
  apply gaussian_hull_eq
  rw [coe_insert,Set.image_insert_eq]
  exact le_antisymm (convexHull_min (Set.insert_subset hi (subset_convexHull ℝ _))
    (convex_convexHull ℝ _)) (convexHull_mono (Set.subset_insert _ _))

#print axioms gaussian_hull_mono
#print axioms gaussian_hull_eq
#print axioms gaussian_hull_insert
end ATG.Geo
