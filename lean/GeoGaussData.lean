import GeoNormal

/-! Directions and half-space indicators for Gaussian edge integrals. -/
noncomputable section
namespace ATG.Geo
open MeasureTheory
open scoped InnerProductSpace

def posGate (x : ℝ) : ℝ := if 0 < x then 1 else 0

@[fun_prop] theorem measurable_posGate : Measurable posGate :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem abs_posGate_le (x : ℝ) : |posGate x| ≤ 1 := by
  unfold posGate
  split <;> simp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def reject (e v : E) : E := v - (⟪v,e⟫_ℝ / ‖e‖^2) • e

def normalAxis (e z : E) (s : ℝ) : E := reject e z + (s / ‖e‖) • e

def wedgeFraction (u v : E) : ℝ :=
  Real.arccos (-⟪u,v⟫_ℝ / (‖u‖ * ‖v‖)) / (2 * Real.pi)

def edgeFraction (a b c d : E) : ℝ :=
  wedgeFraction (reject (a-b) (a-c)) (reject (a-b) (a-d))

def directed (a b c d : E) : ℝ :=
  (⟪a,a-b⟫_ℝ / ‖a-b‖) * edgeFraction a b c d

def vertexTerm (a b c d : E) : ℝ :=
  directed a b c d + directed a c b d + directed a d b c

def edgeOK (a b c d : E) : Prop :=
  a-b ≠ 0 ∧ reject (a-b) (a-c) ≠ 0 ∧ reject (a-b) (a-d) ≠ 0

def vertexOK (a b c d : E) : Prop :=
  edgeOK a b c d ∧ edgeOK a c b d ∧ edgeOK a d b c

end ATG.Geo
