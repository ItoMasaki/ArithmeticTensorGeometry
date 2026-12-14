import CompareTheorem
import Mathlib.Analysis.Complex.Basic

/-! Instantiations of the published comparison and lifting interfaces.
These examples use three sites and the entire ordinary spectrum. -/
noncomputable section
namespace ATG.Ordinary.Examples
open ATG.Precision ATG.Ordinary

def diag (n : ℕ) : Raw (Fin 3) ℚ := (1 : Raw (Fin 3) ℚ).copies (Fin n)

theorem eval_diag (f : Points (Fin 3) ℚ) (n : ℕ) :
    f.val (cls (diag n)) = (n : ℝ) := by
  rw [diag,cls_copies,cls_one,mul_one,Fintype.card_fin,map_natCast]

theorem two_from_three :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ,
      ((diag 2).tensorPow n).Res (((diag 3).tensorPow n).copies (Fin C)) := by
  apply spectral_comparison
  intro f
  rw [eval_diag,eval_diag]
  norm_num

theorem three_not_from_two :
    ¬ ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      ((diag 3).tensorPow n).Res (((diag 2).tensorPow n).copies (Fin C)) := by
  rintro ⟨C,h⟩
  obtain ⟨f⟩ := points_nonempty (ι := Fin 3) (K := ℚ)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((C:ℝ)+1) (by norm_num : (1:ℝ) < 3/2)
  have pos : 0 < n := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, pow_zero] at hn
    have : (0:ℝ) ≤ C := by positivity
    linarith
  have le := f.mono (cls_le.mpr (h n pos))
  rw [cls_copies, Fintype.card_fin, cls_pow, cls_pow, map_pow, map_mul,
    map_natCast, map_pow, eval_diag, eval_diag] at le
  norm_num at le
  rw [div_pow,lt_div_iff₀ (by positivity)] at hn
  exact (not_le.mpr hn) (le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

theorem all_rational_tensors :
    Set.range (fun f : Points (Fin 3) ℚ => fun X : Raw (Fin 3) ℚ => f.val (cls X)) =
    Set.range (fun g : Points (Fin 3) ℂ => fun X : Raw (Fin 3) ℚ =>
      g.val (cls (Raw.map (Rat.castHom ℂ) X))) :=
  joint_evaluations (Rat.castHom ℂ) id

def supports : Bool → Finset (Fin 3) := fun i => if i then Finset.univ else {0,1}

theorem active : Active ℂ supports :=
  active_of_full ℂ ⟨true,rfl⟩

/-- Supports may differ. A full-set label ensures activity here. -/
theorem mixed_supports : DiagonalLift (spectrum ℂ supports active) false 2 :=
  diagonal_ordinary ℂ active 2

#print axioms two_from_three
#print axioms three_not_from_two
#print axioms all_rational_tensors
#print axioms mixed_supports
end ATG.Ordinary.Examples
