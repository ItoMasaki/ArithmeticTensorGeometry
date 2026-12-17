import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Chords below the four-point constraint. Lower endpoint estimates
may be rational, and no division is needed when the total excess vanishes. -/
namespace ATG.Geo
open Real

variable {l r h L H t : ℝ}

/-- Include endpoints, even for a degenerate interval. -/
theorem region_interpolate (low : l ≤ r) (high : r ≤ h) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = (1-t)*l+t*h := by
  rcases (low.trans high).eq_or_lt with eq | lt
  · exact ⟨0, le_rfl, zero_le_one, by simpa using le_antisymm (high.trans_eq eq.symm) low⟩
  have pos := sub_pos.mpr lt
  refine ⟨(r-l)/(h-l), div_nonneg (sub_nonneg.mpr low) pos.le,
    (div_le_one pos).mpr (sub_le_sub_right high _), ?_⟩
  rw [show ∀ x : ℝ, (1-x)*l+x*h = l+x*(h-l) from fun x => by ring,
    div_mul_cancel₀ _ pos.ne']
  ring

/-- The variance term is exact when both endpoint bounds are tight. -/
theorem region_chord (el : L^2 ≤ 8*l*(1-l)) (eh : H^2 ≤ 8*h*(1-h))
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : r = (1-t)*l+t*h) :
    ((1-t)*L+t*H)^2 + t*(1-t)*(8*(h-l)^2+(H-L)^2) ≤ 8*r*(1-r) := by
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_left el (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left eh ht]

/-- A bound at each endpoint yields a linear constraint on the mass
throughout the interval. -/
theorem region_mass {m X : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (el : L^2 ≤ 8*l*(1-l)) (eh : H^2 ≤ 8*h*(1-h))
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : 0 ≤ m) (hx : 0 ≤ X)
    (prod : 8 * (m*(1-((1-t)*l+t*h))) * (m*((1-t)*l+t*h)) ≤ X^2) :
    m*((1-t)*L+t*H) ≤ X := by
  have nn := sub_nonneg.mpr ht'
  have corr : 0 ≤ t*(1-t)*(8*(h-l)^2+(H-L)^2) := by positivity
  have chord := (le_add_of_nonneg_right corr).trans (region_chord el eh ht ht' rfl)
  apply (sq_le_sq₀ (by positivity) hx).mp
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left chord (sq_nonneg m)).trans
    ((by ring : m^2 * (8*((1-t)*l+t*h)*(1-((1-t)*l+t*h))) =
      8 * (m*(1-((1-t)*l+t*h))) * (m*((1-t)*l+t*h))).trans_le prod)

private theorem chord_length (hl : 0 ≤ l) (order : l ≤ h) (hh : h ≤ 1)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (el : L^2 = 8*l*(1-l)) (eh : H^2 = 8*h*(1-h)) :
    8*(h-l)^2+(H-L)^2 ≤ 8*(h-l) := by
  have right := sub_nonneg.mpr hh
  have prod : 8*l*(1-h) ≤ L*H := by
    apply le_of_sq_le_sq _ (mul_nonneg hL hH)
    rw [mul_pow L, el, eh]
    linarith only [mul_nonneg (show 0 ≤ 64*l*(1-h) by positivity) (sub_nonneg.mpr order)]
  linarith only [el,eh,prod]

/-- With exact endpoints, the vertical error is uniformly bounded
by the square root of twice the interval length, including at zero. -/
theorem region_chord_gap (hl : 0 ≤ l) (order : l ≤ h) (hh : h ≤ 1)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (el : L^2 = 8*l*(1-l)) (eh : H^2 = 8*h*(1-h))
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : r = (1-t)*l+t*h) :
    √(8*r*(1-r)) - ((1-t)*L+t*H) ≤ √(2*(h-l)) := by
  have nn := sub_nonneg.mpr ht'
  have delta := sub_nonneg.mpr order
  have variance := mul_le_mul_of_nonneg_left (chord_length hl order hh hL hH el eh)
    (mul_nonneg ht nn)
  have cap : t*(1-t) ≤ 1/4 := by linarith only [sq_nonneg (t-1/2)]
  have bound := variance.trans (mul_le_mul_of_nonneg_right cap (by positivity))
  rw [sub_le_iff_le_add]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [hr,add_sq,sq_sqrt (by positivity)]
  have cross : 0 ≤ 2 * √(2*(h-l)) * ((1-t)*L+t*H) := by positivity
  linarith only [bound,congrArg ((1-t)*·) el,congrArg (t*·) eh,cross]

/-- Rounding the endpoint heights down by at most ε adds at most ε
to the error of the interpolated constraint. -/
theorem region_rounded_gap {ε : ℝ} (hl : 0 ≤ l) (order : l ≤ h) (hh : h ≤ 1)
    (el : √(8*l*(1-l)) - L ≤ ε) (eh : √(8*h*(1-h)) - H ≤ ε)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : r = (1-t)*l+t*h) :
    √(8*r*(1-r)) - ((1-t)*L+t*H) ≤ √(2*(h-l)) + ε := by
  have nr := sub_nonneg.mpr hh
  have nl := sub_nonneg.mpr (order.trans hh)
  have nh := hl.trans order
  have gap := region_chord_gap hl order hh (sqrt_nonneg _) (sqrt_nonneg _)
    (sq_sqrt (by positivity)) (sq_sqrt (by positivity)) ht ht' hr
  linarith only [gap, mul_le_mul_of_nonneg_left el (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left eh ht]

#print axioms region_interpolate
#print axioms region_chord
#print axioms region_mass
#print axioms region_chord_gap
#print axioms region_rounded_gap
end ATG.Geo
