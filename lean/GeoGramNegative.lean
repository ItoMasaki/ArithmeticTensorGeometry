import GeoGramData

/-! A zero-sum weight vector tests the squared distances without
choosing an origin. Removing its first coordinate recovers the
quadratic form of the anchored Gram matrix, with a factor of -2. -/
namespace ATG.Geo
open Matrix Finset

variable {D : Fin 4 → Fin 4 → ℝ}

/-- Eliminate the weight at the anchor using the zero-sum constraint. -/
theorem distanceGram_energy (h : DistanceData D) (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0) :
    (∑ i, ∑ j, w i * w j * D i j ^ 2) =
      -2 * dotProduct (Fin.tail w) (distanceGram D *ᵥ Fin.tail w) := by
  rw [Fin.sum_univ_succ] at hw
  have first := eq_neg_of_add_eq_zero_left hw
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,first,h.diag,h.symm _ 0,
    dotProduct,mulVec,distanceGram,of_apply,Fin.tail]
  ring

/-- The matrix is positive semidefinite exactly when the squared
distance kernel is conditionally negative semidefinite. -/
theorem distanceGram_negative_iff (h : DistanceData D) :
    (distanceGram D).PosSemidef ↔
      ∀ w : Fin 4 → ℝ, ∑ i, w i = 0 → ∑ i, ∑ j, w i * w j * D i j ^ 2 ≤ 0 := by
  constructor
  · intro psd w hw
    rw [distanceGram_energy h w hw]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by simpa using psd.2 (Fin.tail w))
  intro test
  refine ⟨distanceGram_hermitian h,fun x => ?_⟩
  let w : Fin 4 → ℝ := Fin.cons (-(∑ i, x i)) x
  have hw : ∑ i, w i = 0 := by rw [Fin.sum_univ_succ]; simp [w]
  have le := test w hw
  rw [distanceGram_energy h w hw,show Fin.tail w = x from Fin.tail_cons _ _] at le
  rw [star_trivial]
  linarith only [le]

/-- A failed Gram test has a strict, independently checkable witness. -/
theorem distanceGram_obstruction_iff (h : DistanceData D) :
    ¬ (distanceGram D).PosSemidef ↔
      ∃ w : Fin 4 → ℝ, ∑ i, w i = 0 ∧ 0 < ∑ i, ∑ j, w i * w j * D i j ^ 2 := by
  simp only [distanceGram_negative_iff h,not_forall,exists_prop,not_le]

theorem DistanceData.relabel (h : DistanceData D) (e : Equiv.Perm (Fin 4)) :
    DistanceData (fun i j => D (e i) (e j)) :=
  ⟨fun _ _ => h.nn _ _,fun _ _ => h.symm _ _,fun _ => h.diag _⟩

private theorem relabel_psd (h : DistanceData D) (e : Equiv.Perm (Fin 4))
    (psd : (distanceGram D).PosSemidef) :
    (distanceGram (fun i j => D (e i) (e j))).PosSemidef := by
  rw [distanceGram_negative_iff (h.relabel e)]
  intro w hw
  have zero : ∑ i, w (e.symm i) = 0 := (Equiv.sum_comp e.symm w).trans hw
  have le := (distanceGram_negative_iff h).mp psd _ zero
  refine le_trans (le_of_eq ?_) le
  exact Fintype.sum_equiv e _ _ fun i =>
    Fintype.sum_equiv e _ _ fun j => by simp

/-- The decision is unchanged by a different choice of anchor or a
permutation of the three displacement vectors. -/
theorem distanceGram_relabel_iff (h : DistanceData D) (e : Equiv.Perm (Fin 4)) :
    (distanceGram (fun i j => D (e i) (e j))).PosSemidef ↔ (distanceGram D).PosSemidef := by
  refine ⟨fun psd => ?_,relabel_psd h e⟩
  simpa using relabel_psd (h.relabel e) e.symm psd

#print axioms DistanceData.relabel
#print axioms distanceGram_relabel_iff
#print axioms distanceGram_energy
#print axioms distanceGram_negative_iff
#print axioms distanceGram_obstruction_iff
end ATG.Geo
