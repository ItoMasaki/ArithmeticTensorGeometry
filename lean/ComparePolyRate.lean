import Mathlib.Analysis.SpecificLimits.Normed

/-! Polynomial copy counts cannot change an exponential growth rate. -/

namespace ATG.Ordinary
open Filter Topology

theorem poly_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (d : ℕ)
    (bound : ∀ n : ℕ, x^n ≤ ((n:ℝ)+1)^d * y^n) : x ≤ y := by
  by_contra! lt
  have pos : 0 < x := lt_of_le_of_lt hy lt
  have ratio : y/x < 1 := (div_lt_one pos).mpr lt
  have decay : Tendsto (fun n : ℕ => 2^d * ((n:ℝ)^d * (y/x)^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one d (div_nonneg hy hx) ratio).const_mul ((2:ℝ)^d)
  obtain ⟨n,hn,small⟩ :=
    ((eventually_ge_atTop (1:ℕ)).and (decay.eventually (gt_mem_nhds zero_lt_one))).exists
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply not_le_of_gt small
  calc
    (1:ℝ) ≤ ((n:ℝ)+1)^d * (y/x)^n := by
      rw [div_pow,← mul_div_assoc,one_le_div (pow_pos pos n)]
      exact bound n
    _ ≤ (2*(n:ℝ))^d * (y/x)^n :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by rw [two_mul]; exact add_le_add_left hn' _) d)
        (pow_nonneg (div_nonneg hy hx) n)
    _ = _ := by rw [mul_pow,mul_assoc]

#print axioms poly_le
end ATG.Ordinary
