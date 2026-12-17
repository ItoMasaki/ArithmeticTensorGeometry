import GeoAsymData

/-! On a face of the frame cube the width dominates a unit coordinate.
This controls normalization even for coincident points and flat frames. -/
noncomputable section
namespace ATG.Geo
open Finset

theorem gramFrame_smul (r : ℝ) (x : Fin 6 → ℝ) :
    gramFrame (r • x) = r • gramFrame x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gramFrame, WithLp.equiv_symm_pi_apply]

theorem frame_pair_le (x : Fin 6 → ℝ) (i j : Fin 4) :
    dist (gramFrame x i) (gramFrame x j) ≤ frameWidth x := by
  obtain ⟨P,w,d⟩ := gaussian_cuts (gramFrame x)
  rw [← d,frameWidth,← w]
  exact width_mono P.w P.nn (subset_univ _)

theorem frame_width_ge {x : Fin 6 → ℝ} (hx : FrameValid x) : 1 ≤ frameWidth x := by
  have bound (i : Fin 4) (j : Fin 3) : |gramFrame x i j| ≤ frameWidth x := by
    have h := frame_pair_le x i 0
    rw [show gramFrame x 0 = 0 from rfl,dist_zero_right] at h
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (gramFrame x i) j).trans h
  obtain ⟨k,hk⟩ := hx.2
  rw [← hk]
  fin_cases k
  · exact bound 1 0
  · exact bound 2 0
  · exact bound 2 1
  · exact bound 3 0
  · exact bound 3 1
  · exact bound 3 2

variable {x y : Fin 6 → ℝ} {ε : ℝ}

theorem frame_point_lipschitz (he : 0 ≤ ε) (h : ∀ i, |x i - y i| ≤ ε) (i : Fin 4) :
    dist (gramFrame x i) (gramFrame y i) ≤ 2 * ε := by
  have coord (j : Fin 3) : dist (gramFrame x i j) (gramFrame y i j) ≤ ε := by
    fin_cases i <;> fin_cases j <;>
      simp [Real.dist_eq,gramFrame,WithLp.equiv_symm_pi_apply,he,h]
  rw [EuclideanSpace.dist_eq,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, ε ^ 2 := sum_le_sum fun j _ =>
      pow_le_pow_left₀ dist_nonneg (coord j) _
    _ ≤ (2 * ε)^2 := by simp; nlinarith [sq_nonneg ε]

theorem frame_width_lipschitz (he : 0 ≤ ε) (h : ∀ i, |x i - y i| ≤ ε) :
    |frameWidth x - frameWidth y| ≤ 6 * ε := by
  refine ((gaussian_geometry univ univ_nonempty).2.2.2 (gramFrame x) (gramFrame y)).trans ?_
  have z : dist (gramFrame x 0) (gramFrame y 0) ≤ 0 := by simp [gramFrame]
  have b := frame_point_lipschitz he h
  rw [Fin.sum_univ_four]
  exact (add_le_add (add_le_add (add_le_add z (b 1)) (b 2)) (b 3)).trans_eq (by ring)

theorem frame_distance_lipschitz (hx : FrameValid x) (hy : FrameValid y) {ε : ℝ}
    (he : 0 ≤ ε) (h : ∀ i, |x i - y i| ≤ ε) (i j : Fin 4) :
    |frameDistance x i j - frameDistance y i j| ≤ 10 * ε := by
  have wx := frame_width_ge hx
  have wy := frame_width_ge hy
  have px := zero_lt_one.trans_le wx
  have py := zero_lt_one.trans_le wy
  have unit : |frameDistance y i j| ≤ 1 := by
    unfold frameDistance
    rw [abs_of_nonneg (div_nonneg dist_nonneg py.le),div_le_one py]
    exact frame_pair_le y i j
  let d (z : Fin 6 → ℝ) := dist (gramFrame z i) (gramFrame z j)
  have pair : |d x - d y| ≤ 4 * ε := by
    rw [← Real.dist_eq]
    refine (dist_dist_dist_le _ _ _ _).trans ?_
    have b := frame_point_lipschitz he h
    exact (add_le_add (b i) (b j)).trans_eq (by ring)
  have eq : (frameDistance x i j - frameDistance y i j) * frameWidth x =
      d x - d y + frameDistance y i j * (frameWidth y - frameWidth x) := by
    unfold d frameDistance
    rw [sub_mul,div_mul_cancel₀ _ px.ne',mul_sub,div_mul_cancel₀ _ py.ne',sub_add_sub_cancel]
  calc
    _ ≤ |frameDistance x i j - frameDistance y i j| * frameWidth x :=
      le_mul_of_one_le_right (abs_nonneg _) wx
    _ = |d x - d y + frameDistance y i j * (frameWidth y - frameWidth x)| := by
      rw [← eq,abs_mul,abs_of_pos px]
    _ ≤ |d x - d y| + |frameDistance y i j * (frameWidth y - frameWidth x)| :=
      abs_add_le _ _
    _ ≤ 4 * ε + 1 * (6 * ε) := by
      rw [abs_mul,abs_sub_comm (frameWidth y)]
      exact add_le_add pair (mul_le_mul unit (frame_width_lipschitz he h)
        (abs_nonneg _) zero_le_one)
    _ = 10 * ε := by ring

#print axioms frame_distance_lipschitz
#print axioms gramFrame_smul
#print axioms frame_pair_le
#print axioms frame_width_ge
#print axioms frame_point_lipschitz
#print axioms frame_width_lipschitz
end ATG.Geo
