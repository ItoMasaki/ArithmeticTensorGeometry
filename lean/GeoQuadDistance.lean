import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Opposite pair sums for four points in a real inner product space.
Ptolemy controls their product terms. The quadrilateral identity
controls the squares and records the displacement of the midpoints. -/
namespace ATG.Geo

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Euler's quadrilateral identity. The extra squared norm is four
times the squared distance between the midpoints of the diagonals. -/
theorem quad_identity (u v w z : E) :
    dist u z ^ 2 + dist v w ^ 2 + ‖(u - v) + (z - w)‖ ^ 2 =
      dist u v ^ 2 + dist w z ^ 2 + dist u w ^ 2 + dist v z ^ 2 := by
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_comm]
  ring

/-- The displacement after inversion, with both denominators cleared.
No vector needs to be nonzero. -/
private theorem inverse_chord (x y : E) :
    ‖‖x‖ ^ 2 • y - ‖y‖ ^ 2 • x‖ = ‖x‖ * ‖y‖ * ‖x - y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
      real_inner_smul_left, real_inner_smul_right, real_inner_comm x y,
      mul_pow (‖x‖ * ‖y‖), mul_pow ‖x‖ ‖y‖, norm_sub_sq_real]
  ring

private theorem ptolemy_origin (x y z : E) :
    ‖x‖ * ‖y - z‖ ≤ ‖x - y‖ * ‖z‖ + ‖x - z‖ * ‖y‖ := by
  by_cases hx : x = 0
  · rw [hx, norm_zero, zero_mul]
    positivity
  by_cases hy : y = 0
  · simp [hy]
  by_cases hz : z = 0
  · simp [hz]
  have scale : 0 < ‖x‖ * ‖y‖ * ‖z‖ :=
    mul_pos (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)) (norm_pos_iff.mpr hz)
  apply le_of_mul_le_mul_left _ scale
  let F (a b : E) := ‖a‖ ^ 2 • b - ‖b‖ ^ 2 • a
  have eq : ‖x‖ ^ 2 • F y z = ‖y‖ ^ 2 • F x z - ‖z‖ ^ 2 • F x y := by
    simp only [F, smul_sub, smul_smul, mul_comm]
    abel
  have bound : ‖‖x‖ ^ 2 • F y z‖ ≤ ‖‖y‖ ^ 2 • F x z‖ + ‖‖z‖ ^ 2 • F x y‖ := by
    rw [eq]
    exact norm_sub_le _ _
  simp only [norm_smul, Real.norm_of_nonneg (sq_nonneg _), F, inverse_chord] at bound
  linarith only [bound]

/-- Ptolemy's inequality, including repeated points. -/
theorem quad_ptolemy (u v w z : E) :
    dist u z * dist v w ≤ dist u v * dist w z + dist u w * dist v z := by
  simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using ptolemy_origin (u-z) (v-z) (w-z)

/-- The full squared deficit separates the midpoint and Ptolemy contributions. -/
theorem quad_sums_deficit (u v w z : E) :
    (dist u v + dist w z)^2 + (dist u w + dist v z)^2 - (dist u z + dist v w)^2 =
      ‖(u - v) + (z - w)‖^2 +
        2 * (dist u v * dist w z + dist u w * dist v z - dist u z * dist v w) := by
  linarith only [quad_identity u v w z]

theorem quad_sums_sq (u v w z : E) :
    (dist u z + dist v w)^2 ≤ (dist u v + dist w z)^2 + (dist u w + dist v z)^2 := by
  rw [← sub_nonneg, quad_sums_deficit]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr (quad_ptolemy u v w z)))

/-- The largest opposite pair sum is at most sqrt 2 times the second largest. -/
theorem quad_sums_le (u v w z : E) :
    dist u z + dist v w ≤ Real.sqrt 2 * max (dist u v + dist w z) (dist u w + dist v z) := by
  have bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a^2 + b^2 ≤ (Real.sqrt 2 * max a b)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), two_mul]
    exact add_le_add (pow_le_pow_left₀ ha (le_max_left a b) _) (pow_le_pow_left₀ hb (le_max_right a b) _)
  exact le_of_sq_le_sq ((quad_sums_sq u v w z).trans (bound _ _
    (add_nonneg dist_nonneg dist_nonneg) (add_nonneg dist_nonneg dist_nonneg)))
      (mul_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left (add_nonneg dist_nonneg dist_nonneg)))

/-- Equality requires a square, allowing the degenerate one-point case.
The midpoint condition gives a parallelogram, then the two length
conditions make it a rhombus with equal diagonals. -/
theorem quad_sums_eq_iff (u v w z : E) :
    dist u z + dist v w = Real.sqrt 2 * max (dist u v + dist w z) (dist u w + dist v z) ↔
      (u - v) + (z - w) = 0 ∧ dist u v = dist u w ∧ dist u z = dist v w := by
  let a := dist u v + dist w z
  let b := dist u w + dist v z
  let c := dist u z + dist v w
  have ha : 0 ≤ a := add_nonneg dist_nonneg dist_nonneg
  have hb : 0 ≤ b := add_nonneg dist_nonneg dist_nonneg
  have hc : 0 ≤ c := add_nonneg dist_nonneg dist_nonneg
  have hm : 0 ≤ Real.sqrt 2 * max a b :=
    mul_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left ha)
  have sa := pow_le_pow_left₀ ha (le_max_left a b) 2
  have sb := pow_le_pow_left₀ hb (le_max_right a b) 2
  have sides (mid : (u - v) + (z - w) = 0) :
      dist w z = dist u v ∧ dist v z = dist u w := by
    have h : w - z = u - v := by
      rw [show u - v = - (z - w) from eq_neg_of_add_eq_zero_left mid]
      abel
    have k : v - z = u - w := by
      calc
        _ = (u - w) - ((u - v) + (z - w)) := by abel
        _ = _ := by rw [mid, sub_zero]
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, h, k]
    exact ⟨rfl, rfl⟩
  have exactGap (mid : (u - v) + (z - w) = 0) :
      a^2 + b^2 - c^2 = (dist u z - dist v w)^2 := by
    obtain ⟨p, q⟩ := sides mid
    have law := quad_identity u v w z
    rw [p, q, mid, norm_zero] at law
    unfold a b c
    rw [p, q]
    linarith only [law]
  change c = _ * max a b ↔ _
  rw [← sq_eq_sq₀ hc hm, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · intro eq
    have gap : a^2 + b^2 - c^2 = ‖(u - v) + (z - w)‖^2 +
        2 * (dist u v * dist w z + dist u w * dist v z - dist u z * dist v w) :=
      quad_sums_deficit u v w z
    have mid : (u - v) + (z - w) = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      exact le_antisymm (by linarith only [sa, sb, eq, gap, quad_ptolemy u v w z]) (sq_nonneg _)
    have g := exactGap mid
    have ab : a = b := (sq_eq_sq₀ ha hb).mp (by
      linarith only [sa, sb, eq, g, sq_nonneg (dist u z - dist v w)])
    obtain ⟨p, q⟩ := sides mid
    unfold a b at ab
    rw [p, q] at ab
    refine ⟨mid, by linarith only [ab], sub_eq_zero.mp ?_⟩
    apply sq_eq_zero_iff.mp
    exact le_antisymm (by linarith only [sa, sb, eq, g]) (sq_nonneg _)
  · rintro ⟨mid, side, diag⟩
    obtain ⟨p, q⟩ := sides mid
    have ab : a = b := by simp only [a, b, p, q, side]
    have g := exactGap mid
    rw [ab, diag, sub_self] at g
    rw [ab, max_self]
    linarith only [g]

#print axioms quad_identity
#print axioms quad_ptolemy
#print axioms quad_sums_deficit
#print axioms quad_sums_sq
#print axioms quad_sums_le
#print axioms quad_sums_eq_iff
end ATG.Geo
