import Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Finite directional sum for the incoming boundary of one label. -/
noncomputable section
namespace ATG.Boundary.Lattice
open Finset

variable {Λ I : Type} [AddCommGroup Λ] [DecidableEq Λ] [Fintype I] [DecidableEq I]
  (T : Finset Λ) (step : I → Λ) (k : I) (g : Λ →+ ℝ)

/-- Subtracting the internal ports isolates the chosen label's contribution.
For a maximizing k, only the term g (step k) is nonlinear in the direction. -/
theorem directional :
    ∑ p : Input T step k, g p.val.1.val =
      ((Fintype.card I : ℝ) - 1) *
        ((∑ v : Check T step, g v.val) - ∑ o : ↥T, g o.val) +
      T.card * (g (step k) - ∑ i, g (step i)) := by
  have count : (Fintype.card (Other k) : ℝ) = (Fintype.card I : ℝ) - 1 := by
    have hn : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨k⟩
    simp [Other, Fintype.card_subtype_compl, Nat.cast_sub hn]
  have ports : ∑ i, g (step i) = g (step k) + ∑ i : Other k, g (step i.val) := by
    rw [Fintype.sum_eq_add_sum_compl k]
    exact congrArg (g (step k) + ·)
      (sum_subtype _ (fun i => by simp : ∀ i : I, i ∈ ({k}ᶜ : Finset I) ↔ i ≠ k)
        (fun i => g (step i)))
  have all := Fintype.sum_subtype_add_sum_subtype
    (fun p : Check T step × Other k => p.1.val - step p.2.val ∈ T)
    (fun p => g p.1.val)
  have inside := (internal T step k).symm.sum_comp (fun p => g p.val.1.val)
  rw [← inside, Fintype.sum_prod_type, Fintype.sum_prod_type] at all
  simp only [internal, Equiv.coe_fn_symm_mk, map_add,
    sum_add_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_sum,
    count] at all
  rw [ports]
  linarith only [all]

#print axioms directional

/-- Finite weighted directions with zero first moment cancel every linear term.
No continuous directional measure or asymptotic statement is assumed here. -/
theorem centered_flux {D : Type} [Fintype D] [Nonempty I]
    (dir : D → Λ →+ ℝ) (w : D → ℝ) (pick : D → I)
    (top : ∀ d i, dir d (step i) ≤ dir d (step (pick d)))
    (center : ∀ x, ∑ d, w d * dir d x = 0) :
    ∑ d, w d * (∑ p : Input T step (pick d), dir d p.val.1.val) =
      T.card * ∑ d, w d * univ.sup' univ_nonempty (fun i => dir d (step i)) := by
  have mx (d : D) :
      univ.sup' univ_nonempty (fun i => dir d (step i)) = dir d (step (pick d)) :=
    le_antisymm (sup'_le _ _ (fun i _ => top d i)) (le_sup' (fun i => dir d (step i)) (mem_univ (pick d)))
  have cancel {S : Type} [Fintype S] (x : S → Λ) :
      ∑ d, w d * (∑ s, dir d (x s)) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp [center]
  simp only [directional, mx, mul_add, mul_sub, mul_left_comm (w _), sum_add_distrib,
    sum_sub_distrib, ← mul_sum]
  rw [cancel (fun v : Check T step => v.val), cancel (fun o : ↥T => o.val),
    cancel step]
  ring

#print axioms centered_flux
end ATG.Boundary.Lattice
