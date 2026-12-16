import GeoQuadDistance
import GeoFourGap
import GeoTriangleGap
import GeoHilbert

/-! The menu that fails on the Hamming square covers the target on
every placement in a real inner product space. The four side branches
alone suffice, even before charging for the selector. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Finset

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A uniform bound on the sides controls any linear combination of
the diagonals by the Euclidean norm of the two coefficients. -/
theorem quad_weighted_diagonals (u v w z : E) (M r s n : ℝ)
    (hM : 0 ≤ M) (huv : dist u v ≤ M) (huw : dist u w ≤ M)
    (hvz : dist v z ≤ M) (hwz : dist w z ≤ M)
    (hn : 0 ≤ n) (budget : 4 * (r^2 + s^2) ≤ n^2) :
    r * dist u z + s * dist v w ≤ n * M := by
  have diag : dist u z ^ 2 + dist v w ^ 2 ≤ 4 * M^2 := by
    linarith only [quad_identity u v w z, sq_nonneg ‖(u - v) + (z - w)‖,
      pow_le_pow_left₀ dist_nonneg huv 2, pow_le_pow_left₀ dist_nonneg huw 2,
      pow_le_pow_left₀ dist_nonneg hvz 2, pow_le_pow_left₀ dist_nonneg hwz 2]
  apply le_of_sq_le_sq _ (mul_nonneg hn hM)
  calc
    _ ≤ (r^2 + s^2) * (dist u z ^ 2 + dist v w ^ 2) := by
      linarith only [sq_nonneg (r * dist v w - s * dist u z)]
    _ ≤ (r^2 + s^2) * (4 * M^2) := mul_le_mul_of_nonneg_left diag (by positivity)
    _ = 4 * (r^2 + s^2) * M^2 := by ring
    _ ≤ n^2 * M^2 := mul_le_mul_of_nonneg_right budget (sq_nonneg _)
    _ = (n * M)^2 := (mul_pow _ _ _).symm

namespace Clifford

/-- The side branches cover the diagonal demand with a uniform margin. -/
theorem square_hilbert_margin (p : Fin 4 → E) :
    1034 * (∑ i, (t i : ℝ) * hilbertWidth (S i) (square_nonempty i) p) ≤
      1025 * sumPrice (fun i => hilbertWidth (S i) (square_nonempty i) p) x
        (hilbertWidth univ univ_nonempty p) := by
  let W (i : Fin 6) := hilbertWidth (S i) (square_nonempty i) p
  let price := sumPrice W x (hilbertWidth univ univ_nonempty p)
  obtain ⟨P, repr, edge⟩ := hilbert_cuts p
  have total : 0 ≤ hilbertWidth univ univ_nonempty p := by
    rw [← repr]
    exact width_nonneg _ P.nn _
  have pair (i : Fin 6) (a b : Fin 4) (h : S i = {a, b}) : W i = dist (p a) (p b) := by
    unfold W
    rw [← repr, h, edge]
  have side (i : Fin 6) (a b : Fin 4) (hi : i < 4) (h : S i = {a, b}) :
      dist (p a) (p b) ≤ price / 1034 := by
    rw [← pair i a b h, le_div_iff₀ (by norm_num : (0 : ℝ) < 1034), mul_comm]
    have branch := TriangleGap.one_branch W x total i
    rw [x, if_pos hi] at branch
    norm_num at branch
    exact branch
  have first := side 0 0 1 (by decide) rfl
  have bound := quad_weighted_diagonals (p 0) (p 1) (p 3) (p 2) (price / 1034) 9 512 1025
    (dist_nonneg.trans first) first (side 1 0 3 (by decide) rfl) (side 2 1 2 (by decide) rfl)
    ((dist_comm _ _).trans_le (side 3 2 3 (by decide) rfl)) (by norm_num) (by norm_num)
  have demand : (∑ i, (t i : ℝ) * W i) = 9 * W 4 + 512 * W 5 := by
    simp +decide [Fin.sum_univ_succ, t]
  change 1034 * (∑ i, (t i : ℝ) * W i) ≤ 1025 * price
  rw [demand, pair 4 0 2 rfl, pair 5 1 3 rfl]
  linarith only [bound]

/-- The menu pays for the entire demand on any Hilbert placement,
even before adding a selector term. -/
theorem square_hilbert_price (p : Fin 4 → E) :
    (∑ i, (t i : ℝ) * hilbertWidth (S i) (square_nonempty i) p) ≤
      sumPrice (fun i => hilbertWidth (S i) (square_nonempty i) p) x
        (hilbertWidth univ univ_nonempty p) := by
  have nn : 0 ≤ ∑ i, (t i : ℝ) * hilbertWidth (S i) (square_nonempty i) p := by
    obtain ⟨P, repr, _⟩ := hilbert_cuts p
    apply sum_nonneg
    intro i _
    rw [← repr]
    exact mul_nonneg (Nat.cast_nonneg _) (width_nonneg _ P.nn _)
  linarith only [square_hilbert_margin p, nn]

#print axioms quad_weighted_diagonals
#print axioms square_hilbert_margin
#print axioms square_hilbert_price
end Clifford
end ATG.Geo
