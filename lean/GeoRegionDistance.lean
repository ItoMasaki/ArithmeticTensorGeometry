import GeoQuadDistance
import GeoQuadProfile

/-! Euclidean constraints on the three balanced cut masses.
Subtracting the lightest mass from the other two leaves a product
bounded by the singleton mass and the common balanced mass. -/
namespace ATG.Geo
open Finset

variable (P : Cuts (Fin 4))

theorem region_singletons (e : Equiv.Perm (Fin 4)) :
    quadMass P {e 0} + quadMass P {e 1} + quadMass P {e 2} + quadMass P {e 3} =
      quadMass P {0} + quadMass P {1} + quadMass P {2} + quadMass P {3} := by
  simpa [Fin.sum_univ_succ,add_assoc] using
    Equiv.sum_comp e (fun i => quadMass P {i})

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : Fin 4 → E) (pairs : ∀ i j, width P.w {i,j} = dist (y i) (y j))
    (e : Equiv.Perm (Fin 4))
include pairs

/-- The slack in the product constraint is exactly the squared
midpoint displacement term plus twice the Ptolemy slack. -/
theorem region_deficit :
    (quadMass P {0} + quadMass P {1} + quadMass P {2} + quadMass P {3} +
      4 * quadMass P {e 0,e 3}) ^ 2 -
    8 * (quadMass P {e 0,e 1} - quadMass P {e 0,e 3}) *
      (quadMass P {e 0,e 2} - quadMass P {e 0,e 3}) =
    ‖(y (e 0) - y (e 1)) + (y (e 3) - y (e 2))‖ ^ 2 +
      2 * (dist (y (e 0)) (y (e 1)) * dist (y (e 2)) (y (e 3)) +
        dist (y (e 0)) (y (e 2)) * dist (y (e 1)) (y (e 3)) -
        dist (y (e 0)) (y (e 3)) * dist (y (e 1)) (y (e 2))) := by
  have H := quad_profile P e
  rw [← quad_sums_deficit,← region_singletons P e]
  simp only [← pairs,H.d01,H.d23,H.d02,H.d13,H.d03,H.d12]
  ring

/-- The constraint holds for any ordering, including repeated points. -/
theorem region_product :
    8 * (quadMass P {e 0,e 1} - quadMass P {e 0,e 3}) *
      (quadMass P {e 0,e 2} - quadMass P {e 0,e 3}) ≤
      (quadMass P {0} + quadMass P {1} + quadMass P {2} + quadMass P {3} +
        4 * quadMass P {e 0,e 3}) ^ 2 := by
  rw [← sub_nonneg,region_deficit P y pairs e]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (quad_ptolemy _ _ _ _)))

/-- On the ordered region the smaller excess is bounded linearly.
The square attains the constant. -/
theorem region_linear (lo : quadMass P {e 0,e 3} ≤ quadMass P {e 0,e 2})
    (hi : quadMass P {e 0,e 2} ≤ quadMass P {e 0,e 1}) :
    2 * Real.sqrt 2 * (quadMass P {e 0,e 2} - quadMass P {e 0,e 3}) ≤
      quadMass P {0} + quadMass P {1} + quadMass P {2} + quadMass P {3} +
        4 * quadMass P {e 0,e 3} := by
  apply le_of_sq_le_sq _
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (quadMass_nonneg P _) (quadMass_nonneg P _)) (quadMass_nonneg P _))
      (quadMass_nonneg P _)) (mul_nonneg (by norm_num) (quadMass_nonneg P _)))
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [region_product P y pairs e,
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]

#print axioms region_singletons
#print axioms region_deficit
#print axioms region_product
#print axioms region_linear
end ATG.Geo
