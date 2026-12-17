import GeoAsymExample
import GeoAsymWitness
import GeoAsymCompare

/-! A modular comparison with four distinct capacities. The lower and
upper estimates use rational arithmetic and elementary inequalities
for the logarithm. Both retain the two idle branches. -/
noncomputable section
namespace ATG.Geo
open Finset Real ATG.ModOrder ATG.Precision

private theorem idle_log_upper (t : ℝ) (ht : 16 ≤ t) :
    log (4 * (2:ℝ)^t + 2) / log 2 ≤ 2 + t + 1/10000 := by
  have lp : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have big := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht
  have size : (65536:ℝ) ≤ 2^t := by
    rw [← show (2:ℝ) ^ (16:ℕ) = 65536 by norm_num,← rpow_natCast]
    exact big
  have ratio : (4 * (2:ℝ)^t + 2) / (2^2 * (2:ℝ)^t) - 1 ≤ 1/20000 := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith only [size]
  have loss := (log_le_sub_one_of_pos (by positivity)).trans ratio
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,Nat.cast_ofNat,log_rpow (by norm_num : (0:ℝ)<2)] at loss
  rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  linarith only [lp,loss]

theorem asym_example_upper : asymOpt ![1034,1037,1036,1035] 1 9 512 < 8671/1000 := by
  let d : Fin 4 → ℕ := ![1034,1037,1036,1035]
  obtain ⟨P,full,wl,wh,s01,s03,s12,s23,u,v⟩ := asym_example_witness
  have pos : 0 < width P.w univ := by linarith only [wl]
  let D := fun i j => cutDistance P i j / width P.w univ
  have cap (i : Fin 4) : (d i:ℝ) * asymSides D i ≤ 2071/4 := by
    fin_cases i <;> simp [d,D,asymSides,Matrix.cons_val,Nat.cast_ofNat,
      ← mul_div_assoc,div_le_iff₀ pos] <;> linarith only [wl,s01,s03,s12,s23]
  have mass : (∑ i, (2:ℝ) ^ ((d i:ℝ) * asymSides D i)) ≤ 4 * (2:ℝ) ^ (2071/4:ℝ) := by
    have h := sum_le_sum (s := univ) (fun i _ =>
      rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (cap i))
    simpa using h
  have price := (div_le_div_of_nonneg_right (log_le_log (by positivity)
    (add_le_add_left mass (2:ℝ))) (log_pos (by norm_num : (1:ℝ)<2)).le)
  rw [add_comm (2:ℝ),add_comm (2:ℝ)] at price
  have demand : 5120792/10000 ≤ 9 * D 0 2 + 512 * D 1 3 := by
    unfold D
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,le_div_iff₀ pos]
    linarith only [wh,u,v]
  have bound := (asym_bound_iff d 1 (by norm_num : (0:ℝ) ≤ 9)
    (by norm_num : (0:ℝ) ≤ 512) _).mpr le_rfl P full
  rw [asym_quote P pos] at bound
  refine (le_of_mul_le_mul_left bound pos).trans_lt ?_
  change asymPrice d 1 9 512 D < _
  rw [asymPrice,Nat.cast_one]
  linarith only [price.trans (idle_log_upper _ (by norm_num)),demand]

theorem asym_clifford_interval :
    target Clifford.S (diagonalBits 9 512) ≤
      supply Clifford.S (asymBits ![1034,1037,1036,1035]) 1 ∧
    asymOpt ![1034,1037,1036,1035] 1 9 512 ∈ Set.Ioo (8665/1000) (8671/1000) := by
  refine ⟨asym_clifford_comparison _ ?_,asym_example_lower,asym_example_upper⟩
  intro i
  fin_cases i <;> norm_num

#print axioms asym_example_upper
#print axioms asym_clifford_interval
end ATG.Geo
