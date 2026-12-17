import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-! For a real symmetric matrix of order three the seven principal
minors decide positive semidefiniteness. A strictly positive shift
separates the spectrum from the negative axis even for singular input. -/
namespace ATG.Geo
open Matrix

private theorem psd_det {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (h : A.PosSemidef) : 0 ≤ A.det := by
  rw [h.1.det_eq_prod_eigenvalues]
  exact Finset.prod_nonneg fun i _ => by simpa using h.eigenvalues_nonneg i

variable {G : Matrix (Fin 3) (Fin 3) ℝ}

private theorem shift_det (h : G.IsHermitian) (x : ℝ) :
    (G + x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
      x^3 + x^2 * (G 0 0 + G 1 1 + G 2 2) +
      x * ((G 0 0 * G 1 1 - (G 0 1)^2) + (G 0 0 * G 2 2 - (G 0 2)^2) +
        (G 1 1 * G 2 2 - (G 1 2)^2)) + G.det := by
  have sym (i j) : G j i = G i j := h.apply i j
  simp +decide [det_fin_three,one_apply,sym 0 1,sym 0 2,sym 1 2]
  ring

theorem gram3_psd_iff (h : G.IsHermitian) :
    G.PosSemidef ↔ (∀ i, 0 ≤ G i i) ∧
      (∀ i j, 0 ≤ G i i * G j j - (G i j)^2) ∧ 0 ≤ G.det := by
  constructor
  · intro pos
    refine ⟨fun i => ?_,fun i j => ?_,psd_det pos⟩
    · simpa only [det_fin_one,submatrix_apply] using
        psd_det (pos.submatrix (fun _ : Fin 1 => i))
    · have sym : G j i = G i j := h.apply i j
      have minor := psd_det (pos.submatrix ![i,j])
      rw [det_fin_two] at minor
      change 0 ≤ G i i * G j j - G i j * G j i at minor
      rwa [sym,← sq] at minor
  · rintro ⟨diag,pair,det⟩
    have shifted {x : ℝ} (hx : 0 < x) : IsUnit (G + x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      rw [isUnit_iff_isUnit_det,shift_det h]
      have tr := add_nonneg (add_nonneg (diag 0) (diag 1)) (diag 2)
      have minors := add_nonneg (add_nonneg (pair 0 1) (pair 0 2)) (pair 1 2)
      exact (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (pow_pos hx 3) (mul_nonneg (sq_nonneg x) tr))
        (mul_nonneg hx.le minors)) det).ne'.isUnit
    apply h.posSemidef_of_eigenvalues_nonneg
    intro i
    by_contra! neg
    apply spectrum.mem_iff.mp (h.eigenvalues_mem_spectrum_real i)
    simpa only [Algebra.algebraMap_eq_smul_one,neg_smul,neg_add,neg_neg,sub_eq_add_neg,
      add_comm] using (shifted (neg_pos.mpr neg)).neg

#print axioms gram3_psd_iff
end ATG.Geo
