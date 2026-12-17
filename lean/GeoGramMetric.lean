import GeoGramData
import GeoGramMinors

/-! For a pseudometric, the triangle inequalities already certify the
principal minors of order two. Only the determinant remains to check. -/
namespace ATG.Geo

variable {D : Fin 4 → Fin 4 → ℝ}

/-- Four times the Gram minor equals the Heron product for the triangle
with vertices 0, i.succ and j.succ. This also holds at repeated sites. -/
theorem distanceGram_heron (h : DistanceData D) (i j : Fin 3) :
    4 * (distanceGram D i i * distanceGram D j j - (distanceGram D i j)^2) =
      (D 0 i.succ + D 0 j.succ + D i.succ j.succ) *
      (D 0 i.succ + D 0 j.succ - D i.succ j.succ) *
      (D 0 i.succ + D i.succ j.succ - D 0 j.succ) *
      (D 0 j.succ + D i.succ j.succ - D 0 i.succ) := by
  rw [distanceGram_diag h i,distanceGram_diag h j]
  simp only [distanceGram,Matrix.of_apply]
  ring

theorem distanceGram_minor_nonneg (h : DistanceData D)
    (tri : ∀ i j k, D i k ≤ D i j + D j k) (i j : Fin 3) :
    0 ≤ distanceGram D i i * distanceGram D j j - (distanceGram D i j)^2 := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 4)
  rw [distanceGram_heron h]
  have first := tri i.succ 0 j.succ
  rw [h.symm i.succ 0] at first
  have last := tri 0 j.succ i.succ
  rw [h.symm j.succ i.succ] at last
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (add_nonneg (add_nonneg (h.nn _ _) (h.nn _ _)) (h.nn _ _)) (sub_nonneg.mpr first))
      (sub_nonneg.mpr (tri 0 i.succ j.succ))) (sub_nonneg.mpr last)

theorem metric_gram_iff (h : DistanceData D) (tri : ∀ i j k, D i k ≤ D i j + D j k) :
    (distanceGram D).PosSemidef ↔ 0 ≤ (distanceGram D).det := by
  rw [gram3_psd_iff (distanceGram_hermitian h)]
  exact ⟨fun H => H.2.2,fun det => ⟨fun i => by rw [distanceGram_diag h]; exact sq_nonneg _,
    distanceGram_minor_nonneg h tri,det⟩⟩

theorem cut_gram_iff (P : Cuts (Fin 4)) :
    (distanceGram (cutDistance P)).PosSemidef ↔ 0 ≤ (distanceGram (cutDistance P)).det :=
  metric_gram_iff (cutDistance_data P) (cutDistance_triangle P)

#print axioms distanceGram_heron
#print axioms distanceGram_minor_nonneg
#print axioms metric_gram_iff
#print axioms cut_gram_iff
end ATG.Geo
