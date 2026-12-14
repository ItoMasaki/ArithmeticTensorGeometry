import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith

/-! Chamber poles for a finite arrangement of normals. A direction is
represented by the real linear functional giving its projection. -/
noncomputable section
namespace ATG.Boundary.Poles
open Finset

variable {I : Type} [Fintype I]

/-- A coordinate subfamily of the projections has squared norm one. -/
theorem coordinate_bound {K : Type} [Fintype K] (p : I → ℝ) (coord : K ↪ I)
    (unit : ∑ k, (p (coord k))^2 = 1) : 1 ≤ ∑ i, |p i| := by
  classical
  calc
    1 = ∑ k, (p (coord k))^2 := unit.symm
    _ ≤ ∑ k, |p (coord k)| := by
      refine sum_le_sum fun k _ => ?_
      have h : (p (coord k))^2 ≤ 1 :=
        (single_le_sum (f := fun j => (p (coord j))^2)
          (fun _ _ => sq_nonneg _) (mem_univ k)).trans_eq unit
      have hu : |p (coord k)| ≤ 1 := by
        nlinarith [sq_abs (p (coord k))]
      nlinarith [sq_abs (p (coord k)), abs_nonneg (p (coord k))]
    _ = ∑ i ∈ univ.image coord, |p i| := by rw [sum_image coord.injective.injOn]
    _ ≤ ∑ i, |p i| := sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)

variable {V : Type} [AddCommGroup V] [Module ℝ V] (normal : I → V) (g : V →ₗ[ℝ] ℝ)

/-- Boolean signs index the open chambers; signs not realized by a
direction are harmless competitors in the maximum. -/
def signs (i : I) : Bool := decide (0 < g (normal i))

def pole (s : I → Bool) : V := ∑ i, if s i then normal i else -normal i

theorem projection (s : I → Bool) :
    g (pole normal s) = ∑ i, if s i then g (normal i) else -g (normal i) := by
  simp [pole, map_sum, apply_ite g]

theorem peak :
    g (pole normal (signs normal g)) = ∑ i, |g (normal i)| := by
  rw [projection]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 < g (normal i)
  · simp [signs, h, abs_of_pos h]
  · simp [signs, h, abs_of_nonpos (le_of_not_gt h)]

theorem strict (generic : ∀ i, g (normal i) ≠ 0) (s : I → Bool)
    (ne : s ≠ signs normal g) : g (pole normal s) < g (pole normal (signs normal g)) := by
  rw [peak, projection]
  have h : ∃ i, s i ≠ signs normal g i := by
    by_contra! eq
    exact ne (funext eq)
  obtain ⟨i,hi⟩ := h
  apply sum_lt_sum
  · intro j _
    split
    · exact le_abs_self _
    · exact neg_le_abs _
  · refine ⟨i, mem_univ _, ?_⟩
    rcases lt_or_gt_of_ne (generic i) with neg|pos
    · simp [signs, not_lt.mpr neg.le] at hi
      simp [hi, abs_of_neg neg]
      linarith
    · simp [signs, pos] at hi
      simp [hi, abs_of_pos pos]
      linarith

#print axioms coordinate_bound
#print axioms strict

/-- One dilation, determined by the common terminal bound, works in every
strict chamber. The resulting maximizing pole dominates all terminals. -/
theorem scaled_peak {J : Type} (terminal : J → V) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ j, g (terminal j) ≤ C)
    (generic : ∀ i, g (normal i) ≠ 0)
    (lower : 1 ≤ ∑ i, |g (normal i)|) :
    let p := fun s => (C+1) • pole normal s
    (∀ s, s ≠ signs normal g → g (p s) < g (p (signs normal g))) ∧
    (∀ j, g (terminal j) < g (p (signs normal g))) := by
  have hp : 0 < C+1 := by linarith
  constructor
  · intro s hs
    simp only [map_smul, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (strict normal g generic s hs) hp
  · intro j
    simp only [map_smul, smul_eq_mul, peak]
    exact (bound j).trans_lt (by nlinarith)

#print axioms scaled_peak

section Coordinates
variable {K J : Type} [Fintype K] [Fintype J] (coord : K ↪ I)
  (terminal : J → V) (x : J → K → ℝ)

/-- A coarse common dilation needs only a finite list of terminal coordinates. -/
def radius := ∑ j, ∑ c, |x j c|

theorem normalized_peak
    (repr : ∀ j, terminal j = ∑ c, x j c • normal (coord c))
    (unit : ∑ c, (g (normal (coord c)))^2 = 1)
    (generic : ∀ i, g (normal i) ≠ 0) :
    let p := fun s => (radius x + 1) • pole normal s
    (∀ s, s ≠ signs normal g → g (p s) < g (p (signs normal g))) ∧
    (∀ j, g (terminal j) < g (p (signs normal g))) := by
  have h (j : J) : 0 ≤ ∑ c, |x j c| := sum_nonneg fun _ _ => abs_nonneg _
  refine scaled_peak normal g terminal (sum_nonneg fun j _ => h j) ?_ generic
    (coordinate_bound (fun i => g (normal i)) coord unit)
  intro j
  rw [repr, map_sum]
  apply le_trans _ (single_le_sum (f := fun i => ∑ c, |x i c|) (fun i _ => h i) (mem_univ j))
  refine sum_le_sum fun c _ => ?_
  have hs : (g (normal (coord c)))^2 ≤ 1 :=
    (single_le_sum (f := fun i => (g (normal (coord i)))^2)
      (fun _ _ => sq_nonneg _) (mem_univ c)).trans_eq unit
  have hu : |g (normal (coord c))| ≤ 1 := by
    nlinarith [sq_abs (g (normal (coord c)))]
  rw [map_smul, smul_eq_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hu

#print axioms normalized_peak
end Coordinates
end ATG.Boundary.Poles
