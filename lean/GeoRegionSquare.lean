import GeoRegionDistance
import GeoQuadSharp

/-! Sharpness of the ordered linear cut constraint on the unit square. -/
namespace ATG.Geo
open Finset Real

/-- The two larger masses coincide and exceed the third by √2 − 1.
The linear bound is tight for every cut representation of these distances. -/
theorem region_square (P : Cuts (Fin 4)) (pairs : ∀ i j, width P.w {i,j} = squareWidth i j) :
    quadMass P {0,1} = quadMass P {0,3} ∧
    quadMass P {0,3} - quadMass P {0,2} = √2 - 1 ∧
    quadMass P {0,2} < quadMass P {0,3} ∧
    2 * √2 * (quadMass P {0,3} - quadMass P {0,2}) =
      quadMass P {0} + quadMass P {1} + quadMass P {2} + quadMass P {3} +
        4 * quadMass P {0,2} := by
  obtain ⟨a,b,c,d,f,g⟩ := square_widths
  have H := quad_profile P (Equiv.refl _)
  obtain ⟨_,d01,d23,d02,d13,d03,d12⟩ := H
  simp only [Equiv.refl_apply,pairs,a,b,c,d,f,g] at d01 d23 d02 d13 d03 d12
  have excess : quadMass P {0,3} - quadMass P {0,2} = √2 - 1 := by
    linarith only [d02,d13,d03,d12]
  have strict : (1:ℝ) < √2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
  refine ⟨by linarith only [d01,d23,d03,d12],excess,by linarith only [excess,strict],?_⟩
  rw [excess]
  linarith only [d01,d23,d03,d12,d02,d13,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- A larger coefficient would already fail for a planar placement. -/
theorem region_constant_limit {r : ℝ}
    (bound : ∀ P : Cuts (Fin 4),
      (∀ i j, width P.w {i,j} = dist (unitSquare i) (unitSquare j)) →
      quadMass P {0,2} ≤ quadMass P {0,3} → quadMass P {0,3} ≤ quadMass P {0,1} →
      r * (quadMass P {0,3} - quadMass P {0,2}) ≤
        quadMass P {0} + quadMass P {1} + quadMass P {2} + quadMass P {3} +
          4 * quadMass P {0,2}) :
    r ≤ 2 * √2 := by
  obtain ⟨P,w,pairs⟩ := hilbert_cuts unitSquare
  obtain ⟨eq,_,strict,tight⟩ := region_square P (fun i j => w _ (by simp))
  exact le_of_mul_le_mul_right ((bound P pairs strict.le eq.ge).trans_eq tight.symm)
    (sub_pos.mpr strict)

#print axioms region_square
#print axioms region_constant_limit
end ATG.Geo
