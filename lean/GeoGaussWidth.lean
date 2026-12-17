import GeoGaussSupport
import GeoGaussFlat

/-! A closed formula for the full width of any four labeled points.
The scalar function is used on distance tables with positive semidefinite
anchored Gram matrix. A tight triangle covers every singular denominator. -/
noncomputable section
namespace ATG.Geo
open Finset
open scoped Classical

def gramWidth (D : Fin 4 → Fin 4 → ℝ) : ℝ :=
  if strictTriples D then edgeWidth D else cutWidthLower D

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hilbert_width_gram (p : Fin 4 → E) :
    hilbertWidth univ univ_nonempty p = gramWidth (fun i j => dist (p i) (p j)) := by
  unfold gramWidth
  split
  · rename_i h
    obtain ⟨q,pairs,_⟩ := four_site_compression p
    rw [hilbert_realization _ _ p q pairs]
    simp_rw [pairs] at h ⊢
    exact gaussian_width_edges q h
  · exact nonstrict_hilbert_width p (by assumption)

theorem gaussian_width_gram [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : Fin 4 → E) :
    gaussianWidth univ univ_nonempty p = gramWidth (fun i j => dist (p i) (p j)) :=
  (hilbert_realization _ _ p p (fun _ _ => rfl)).symm.trans (hilbert_width_gram p)

theorem gram_width_realization {D : Fin 4 → Fin 4 → ℝ} (data : DistanceData D)
    (n : ℕ) (δ : ℝ) :
    (∃ p : Fin 4 → EuclideanSpace ℝ (Fin n), (∀ i j, D i j = dist (p i) (p j)) ∧
      gaussianWidth univ univ_nonempty p = δ) ↔
    (distanceGram D).PosSemidef ∧ (distanceGram D).rank ≤ n ∧ δ = gramWidth D := by
  constructor
  · rintro ⟨p,pairs,rfl⟩
    have h := (realizable_iff_rank data n).mp ⟨p,pairs⟩
    exact ⟨h.1,h.2,by rw [gaussian_width_gram,show D = _ from funext fun i => funext (pairs i)]⟩
  rintro ⟨psd,dim,rfl⟩
  obtain ⟨p,pairs⟩ := (realizable_iff_rank data n).mpr ⟨psd,dim⟩
  exact ⟨p,pairs,by rw [gaussian_width_gram,show D = _ from funext fun i => funext (pairs i)]⟩

theorem gram_full_width_iff (P : Cuts (Fin 4)) :
    GramFull P ↔ 0 ≤ (distanceGram (cutDistance P)).det ∧
      width P.w univ = gramWidth (cutDistance P) := by
  have eq (h : 0 ≤ (distanceGram (cutDistance P)).det) :
      hilbertWidth univ univ_nonempty (gramPlacement P h) = gramWidth (cutDistance P) := by
    rw [hilbert_width_gram]
    simp_rw [← gramPlacement_pairs P h]
  constructor
  · rintro ⟨h,w⟩
    exact ⟨h,w.trans (eq h)⟩
  rintro ⟨h,w⟩
  exact ⟨h,w.trans (eq h).symm⟩

theorem gram_width_interval {D : Fin 4 → Fin 4 → ℝ} (data : DistanceData D)
    (psd : (distanceGram D).PosSemidef) :
    cutWidthLower D ≤ gramWidth D ∧ gramWidth D ≤ cutWidthUpper D := by
  obtain ⟨_,⟨P,rfl,rfl,full⟩,_⟩ := unique_geometric_width ((realizable_iff_gram data).mpr psd)
  exact (cut_width_interval data _).mp ⟨P,rfl,((gram_full_width_iff P).mp full).2⟩

#print axioms hilbert_width_gram
#print axioms gaussian_width_gram
#print axioms gram_width_realization
#print axioms gram_full_width_iff
#print axioms gram_width_interval
end ATG.Geo
