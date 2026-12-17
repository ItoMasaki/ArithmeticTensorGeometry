import GeoRateCounterRun
import PrecisionBudgetCriterion

/-! An unbounded family of normalized Hamming comparisons. The two
crossing cuts give unit sides and diagonals of width two. At n = 517r,
k = r, the grid price is 1036r and the repeated demand is 1042r.
This is an obstruction for arbitrary cut weights. -/
noncomputable section
namespace ATG.Geo.Clifford
open ATG.Precision Finset

local notation "W" => (fun i => width square.w (S i))
local notation "δ" => width square.w univ

theorem square_width_pos (i : Fin 6) : 0 < W i := by
  simp only [square_edge]
  split <;> norm_num

theorem square_grid_caps (r : ℕ) :
    budgetCaps W (↑(517*r : ℕ) * δ) =
      fun i => if i < 4 then 1034*r else 517*r := by
  funext i
  rw [budgetCaps,square_total,square_edge]
  split
  · rw [div_one,show (↑(517*r : ℕ) : ℝ)*2 = ↑(1034*r : ℕ) by push_cast; ring]
    rw [Nat.floor_natCast]
  · rw [mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [Nat.floor_natCast]

theorem square_grid_comparison (r : ℕ) (hr : 0 < r) :
    target S (fun i => t i * r) ≤ supply S (budgetCaps W (↑(517*r : ℕ) * δ)) r := by
  rw [square_grid_caps]
  apply (square_scaled_comparison r hr).trans
  apply supply_bits_mono
  intro i
  simp only [x]
  split <;> simp

theorem square_grid_demand (r : ℕ) :
    demandCost W (fun i => t i * r) = 1042 * r := by
  unfold demandCost
  rw [← square_demand,sum_mul]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_mul,mul_right_comm]

theorem square_grid_gap (r : ℕ) (hr : 0 < r) :
    (1+1/259 : ℝ) * ((↑(517*r : ℕ) + (r:ℝ)) * δ) < demandCost W (fun i => t i * r) := by
  rw [square_grid_demand,square_total]
  push_cast
  linarith only [show 0 < (r:ℝ) by exact_mod_cast hr]

/-- Remove r-1 short diagonal bits to reach the minimal violating demand
(8r+1, 512r). Its price is exactly two above the tolerance threshold. -/
theorem square_grid_frontier (r : ℕ) (hr : 0 < r) :
    let u := fun i : Fin 6 => if i = 4 then 8*r+1 else if i = 5 then 512*r else 0
    MinimalExcess W ((1+1/259) * ((↑(517*r : ℕ) + (r:ℝ)) * δ)) u ∧
      target S u ≤ supply S (budgetCaps W (↑(517*r : ℕ) * δ)) r := by
  intro u
  have cost : demandCost W u = 1040 * r + 2 := by
    simp +decide [demandCost,square_edge,Fin.sum_univ_succ,u]
    ring
  constructor
  · unfold MinimalExcess
    rw [cost,square_total]
    push_cast
    constructor
    · linarith
    intro i hi
    have h : i = 4 ∨ i = 5 := by
      by_contra! bad
      simp [u,bad.1,bad.2] at hi
    rcases h with rfl|rfl <;> rw [square_edge,if_neg (by decide)] <;> linarith
  · refine (target_bits_mono S u (fun i => t i * r) ?_).trans (square_grid_comparison r hr)
    intro i
    simp only [u,t]
    split_ifs <;> omega

theorem square_not_gridRateTest : ¬ GridRateTest S W δ := by
  intro test
  obtain ⟨N,bound⟩ := test (1/259) (by norm_num)
  exact (not_le_of_gt (square_grid_gap (N+1) (Nat.succ_pos _)))
    (bound (517*(N+1)) (N+1) (by omega) _ (square_grid_comparison _ (Nat.succ_pos _)))

theorem square_not_peakRateTest : ¬ PeakRateTest S W δ :=
  fun test => square_not_gridRateTest ((peakRateTest_iff_gridRateTest S square_width_pos
    (by rw [square_total]; norm_num : 0 < δ)).mp test)

theorem square_not_frontierRateTest : ¬ FrontierRateTest S W δ := by
  intro test
  obtain ⟨N,bound⟩ := test (1/259) (by norm_num)
  obtain ⟨frontier,comparison⟩ := square_grid_frontier (N+1) (Nat.succ_pos _)
  exact bound (517*(N+1)) (N+1) (by omega) _ frontier comparison

#print axioms square_width_pos
#print axioms square_grid_caps
#print axioms square_grid_comparison
#print axioms square_grid_demand
#print axioms square_grid_gap
#print axioms square_grid_frontier
#print axioms square_not_gridRateTest
#print axioms square_not_peakRateTest
#print axioms square_not_frontierRateTest
end ATG.Geo.Clifford
