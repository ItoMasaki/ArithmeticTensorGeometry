import GeoGramRealize
import GeoGramMetric
import GeoGramNegative
import GeoRegionTarget

/-! For cut distances the lower-order principal minors are automatic.
One determinant separates impossible, planar and genuinely spatial
profiles. The test for pairs is stronger than the product constraints. -/
namespace ATG.Geo
open Finset ATG.Partition ATG.Precision ATG.ModOrder

variable {D : Fin 4 → Fin 4 → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem four_site_compression (p : Fin 4 → E) :
    ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 3),
      (∀ i j, dist (p i) (p j) = dist (q i) (q j)) ∧
      ∀ s hs, hilbertWidth s hs p = hilbertWidth s hs q := by
  let d := fun i j => dist (p i) (p j)
  have data : DistanceData d := ⟨fun _ _ => dist_nonneg,fun _ _ => dist_comm _ _,
    fun _ => dist_self _⟩
  obtain ⟨q,hq⟩ := (realizable_iff_gram data).mpr (distanceGram_psd p (fun _ _ => rfl))
  exact ⟨q,hq,fun s hs => hilbert_congr s hs p q hq⟩

theorem not_realizable_iff (h : DistanceData D) :
    ¬ RealizableIn D 3 ↔
      ∃ w : Fin 4 → ℝ, ∑ i, w i = 0 ∧ 0 < ∑ i, ∑ j, w i * w j * D i j ^ 2 := by
  rw [realizable_iff_gram h,distanceGram_obstruction_iff h]

theorem metric_realizable_iff (h : DistanceData D)
    (tri : ∀ i j k, D i k ≤ D i j + D j k) :
    RealizableIn D 3 ↔ 0 ≤ (distanceGram D).det := by
  rw [realizable_iff_gram h,metric_gram_iff h tri]

variable (P : Cuts (Fin 4))

theorem cut_realizable_iff :
    RealizableIn (cutDistance P) 3 ↔ 0 ≤ (distanceGram (cutDistance P)).det :=
  metric_realizable_iff (cutDistance_data P) (cutDistance_triangle P)

theorem cut_planar_iff :
    RealizableIn (cutDistance P) 2 ↔ (distanceGram (cutDistance P)).det = 0 := by
  rw [planar_iff_gram (cutDistance_data P),cut_gram_iff]
  exact ⟨And.right,fun h => ⟨h.ge,h⟩⟩

theorem cut_spatial_iff :
    RealizableIn (cutDistance P) 3 ∧ ¬ RealizableIn (cutDistance P) 2 ↔
      0 < (distanceGram (cutDistance P)).det := by
  rw [cut_realizable_iff,cut_planar_iff]
  exact ⟨fun ⟨le,ne⟩ => lt_of_le_of_ne le (Ne.symm ne),fun lt => ⟨lt.le,lt.ne'⟩⟩

theorem gram_implies_region (det : 0 ≤ (distanceGram (cutDistance P)).det) :
    RegionAdmissible P := by
  obtain ⟨p,hp⟩ := (cut_realizable_iff P).mpr det
  exact region_of_pairs P p hp

theorem four_gram_target {I D' : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {σ : D' → RegionChord} (det : 0 ≤ (distanceGram (cutDistance P)).det)
    (cover : CoversRatios σ) (S : I → Finset (Fin 4))
    (test : ∀ t x k, target S t ≤ supply S x k →
      RegionCover σ (cutPayoff cuts S t S x k) 0) : P.TargetTest S :=
  four_region_target (gram_implies_region P det) cover S test

#print axioms four_site_compression
#print axioms not_realizable_iff
#print axioms metric_realizable_iff
#print axioms cut_realizable_iff
#print axioms cut_planar_iff
#print axioms cut_spatial_iff
#print axioms gram_implies_region
#print axioms four_gram_target
end ATG.Geo
