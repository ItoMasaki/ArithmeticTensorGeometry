import SliceBase
import SliceProjector

/-! Coordinate action on a tensor and the trace identity for an isotropic flattening. -/
noncomputable section
namespace ATG.Slices
open ATG.ModOrder Finset
open scoped Classical

variable {ι : Type} [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]

def act (i : ι) (P : Matrix (A i) (A i) ℝ) (X : Key A → ℝ) : Key A → ℝ :=
  fun x => ∑ a, P (x i) a * X (Function.update x i a)

variable [Fintype ι]

def pairing (X Y : Key A → ℝ) : ℝ := ∑ x, X x * Y x

/-- Isotropy turns the pairing with an action on one coordinate into
the trace of the acting matrix times the mass per row. -/
theorem gram_mass {X : Key A → ℝ} (hX : Isotropic X) (i : ι)
    (P : Matrix (A i) (A i) ℝ) :
    pairing X (act i P X) = (∑ a, P a a) * (mass X / (Fintype.card (A i) : ℝ)) := by
  calc
    pairing X (act i P X) =
        ∑ b, ∑ a, P a b * ∑ x : Key A,
          if x i = a then X x * X (Function.update x i b) else 0 := by
      simp only [pairing, act, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm (s := (univ : Finset (A i)))]
      refine sum_congr rfl fun x _ => ?_
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
      exact mul_left_comm _ _ _
    _ = _ := by
      simp only [hX i, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, sum_mul]

#print axioms gram_mass
end ATG.Slices
