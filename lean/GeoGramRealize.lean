import GeoGramData
import GeoGramRank

/-! The three columns based at site zero encode all six distances.
Zero distances are allowed. A Hilbert realization always compresses
to three dimensions, and the exact minimum is the Gram rank. -/
noncomputable section
namespace ATG.Geo
open Finset Matrix
open scoped InnerProductSpace

variable {D : Fin 4 → Fin 4 → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def RealizableIn (D : Fin 4 → Fin 4 → ℝ) (n : ℕ) : Prop :=
  ∃ p : Fin 4 → EuclideanSpace ℝ (Fin n), ∀ i j, D i j = dist (p i) (p j)

theorem distanceGram_inner (p : Fin 4 → E) (pairs : ∀ i j, D i j = dist (p i) (p j))
    (i j : Fin 3) : distanceGram D i j =
      ⟪p i.succ - p 0,p j.succ - p 0⟫_ℝ := by
  simp only [distanceGram,of_apply,pairs,dist_eq_norm,← real_inner_self_eq_norm_sq,
    inner_sub_left,inner_sub_right,real_inner_comm]
  ring

theorem distanceGram_psd (p : Fin 4 → E) (pairs : ∀ i j, D i j = dist (p i) (p j)) :
    (distanceGram D).PosSemidef := by
  have h : DistanceData D := by
    simp only [funext (fun i => funext (pairs i))]
    exact ⟨fun _ _ => dist_nonneg,fun i j => dist_comm _ _,fun i => dist_self _⟩
  refine ⟨distanceGram_hermitian h,fun x => ?_⟩
  let u := ∑ i : Fin 3, x i • (p i.succ - p 0)
  have pos : 0 ≤ ⟪u,u⟫_ℝ := real_inner_self_nonneg
  simpa only [u,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    star_trivial,dotProduct,mulVec,distanceGram_inner p pairs,mul_sum,real_inner_comm,mul_comm,mul_left_comm,mul_assoc] using pos

/-- Turn a Gram factor into actual coordinates with site zero at the origin. -/
theorem distanceGram_place (h : DistanceData D) (v : Fin 3 → E)
    (inner : ∀ i j, distanceGram D i j = ⟪v i,v j⟫_ℝ) :
    ∀ i j : Fin 4, D i j = dist (Fin.cons (α := fun _ => E) (0:E) v i) (Fin.cons (α := fun _ => E) (0:E) v j) := by
  have norm (i : Fin 3) : D 0 i.succ = ‖v i‖ := by
    apply (sq_eq_sq₀ (h.nn _ _) (norm_nonneg _)).mp
    rw [← distanceGram_diag h,inner,real_inner_self_eq_norm_sq]
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [h.diag]
  · simpa using norm _
  · simpa only [Fin.cons_zero,Fin.cons_succ,dist_zero_right,h.symm _ 0] using norm _
  · rename_i i j
    simp only [Fin.cons_succ,dist_eq_norm]
    apply (sq_eq_sq₀ (h.nn _ _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,← norm,← norm,← inner,distanceGram,of_apply]
    ring

theorem realizable_iff_rank (h : DistanceData D) (n : ℕ) :
    RealizableIn D n ↔ (distanceGram D).PosSemidef ∧ (distanceGram D).rank ≤ n := by
  constructor
  · rintro ⟨p,pairs⟩
    have psd := distanceGram_psd p pairs
    exact ⟨psd,(gram_factor_dim psd n).mp ⟨_,distanceGram_inner p pairs⟩⟩
  rintro ⟨psd,le⟩
  obtain ⟨v,hv⟩ := (gram_factor_dim psd n).mpr le
  exact ⟨_,distanceGram_place h v hv⟩

theorem realizable_iff_gram (h : DistanceData D) :
    RealizableIn D 3 ↔ (distanceGram D).PosSemidef := by
  rw [realizable_iff_rank h,and_iff_left (distanceGram D).rank_le_height]

theorem planar_iff_gram (h : DistanceData D) :
    RealizableIn D 2 ↔ (distanceGram D).PosSemidef ∧ (distanceGram D).det = 0 := by
  rw [realizable_iff_rank h,gram_rank_two_iff]

#print axioms distanceGram_inner
#print axioms distanceGram_psd
#print axioms distanceGram_place
#print axioms realizable_iff_rank
#print axioms realizable_iff_gram
#print axioms planar_iff_gram
end ATG.Geo
