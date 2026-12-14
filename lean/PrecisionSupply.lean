import ModTrans
import PrecisionBlock
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The diagonal supply tensor and the cost of summing its finitely many
branches at a positive spectral scale. -/

noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset

variable {I ι : Type} [Fintype I] [DecidableEq ι]
  (S : I → Finset ι) (x : I → ℕ) (k : ℕ)

/-- Every site sees the extra selector and the direct-sum branch.
The diagonal label is visible precisely on sites of that branch. -/
abbrev SupplyAxis (i : ι) :=
  Fin (2^k) × Σ p : I, (i ∈ S p → Fin (2^x p))

/-- The full-set selector times the direct sum of binary diagonal powers.
At sites outside the chosen subset the local label has a unique value. -/
def supply : Based ι := by
  classical
  refine ⟨SupplyAxis S x k, fun u =>
    if ∃ (j : Fin (2^k)) (p : I) (v : Fin (2^x p)),
        ∀ i, u i = (j, ⟨p, fun _ => v⟩) then 1 else 0, ?_⟩
  refine ⟨0, fun u => ?_⟩
  dsimp only
  split
  · exact Height.one 0
  · exact Height.zero 0

/-- In particular the unaugmented supply (k = 0) has a unit entry. -/
theorem supply_unit [Nonempty I] :
    ∃ u, (supply S x k).entries u = 1 := by
  obtain ⟨p⟩ := ‹Nonempty I›
  let j : Fin (2^k) := ⟨0, by positivity⟩
  let v : Fin (2^x p) := ⟨0, by positivity⟩
  refine ⟨fun _ => (j, ⟨p, fun _ => v⟩), ?_⟩
  exact if_pos ⟨j, p, v, fun _ => rfl⟩

/-- At any positive scale the cost of the finite sum is at most one branch
cost plus the scale times the binary logarithm of the branch count. -/
theorem supply_cost (width : I → ℝ) (x : I → ℕ) (a : ℝ) (ha : 0 < a) [Nonempty I] :
    ∃ i, a * (Real.log (∑ j, (2:ℝ) ^ ((x j : ℝ) * width j / a)) / Real.log 2) ≤
      (x i : ℝ)*width i + a * (Real.log (Fintype.card I) / Real.log 2) := by
  let v (j : I) := (2:ℝ) ^ ((x j : ℝ) * width j / a)
  have hp (j : I) : 0 < v j := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨i, _, hi⟩ := exists_max_image univ v univ_nonempty
  have bound : ∑ j, v j ≤ (Fintype.card I : ℝ) * v i := by
    simpa using (sum_le_sum hi : ∑ j, v j ≤ ∑ _j : I, v i)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (Fintype.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hlog := Real.log_le_log (sum_pos (fun j _ => hp j) univ_nonempty) bound
  refine ⟨i, (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog h₂.le) ha.le).trans ?_⟩
  rw [Real.log_mul hc (hp i).ne', add_div, mul_add]
  unfold v
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2), mul_div_cancel_right₀ _ h₂.ne',
    mul_div_cancel₀ _ ha.ne', add_comm]

#print axioms supply_unit
#print axioms supply_cost
end ATG.Precision
