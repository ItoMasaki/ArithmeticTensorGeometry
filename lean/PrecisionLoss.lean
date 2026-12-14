import PrecisionLimit

/-! From the absence of a linear deficit to a nonnegative sublinear error. -/

namespace ATG.Precision
open Filter Asymptotics

variable {w c l : ℕ → ℝ} {n : ℕ → ℕ} {delta : ℝ}

/-- If no sequence of growing indices witnesses a uniform positive gap per
unit size, the positive part of the deficit is a valid little-o loss. -/
theorem loss_of_no_gap (grow : Tendsto n atTop atTop)
    (noGap : ∀ (ε : ℝ), 0 < ε → ∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop →
      (∀ m, c (σ m) + l (σ m) * delta + ε * n (σ m) ≤ w (σ m)) → False) :
    (fun m => max 0 (w m - (c m + l m * delta))) =o[atTop] (fun m => (n m : ℝ)) := by
  refine IsLittleO.of_bound fun ε he => ?_
  by_contra h
  obtain ⟨σ, hσ, bad⟩ := frequently_iff_seq_forall.mp
    ((not_eventually.mp h).and_eventually (grow.eventually_gt_atTop 0))
  refine noGap ε he σ hσ fun m => ?_
  obtain ⟨hne, hm⟩ := bad m
  have hp : (0 : ℝ) < n (σ m) := Nat.cast_pos.mpr hm
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg hp.le,
    not_le, lt_max_iff] at hne
  exact (lt_sub_iff_add_lt'.mp (hne.resolve_left (not_lt.mpr (mul_pos he hp).le))).le

/-- A sublinear auxiliary cost times any fixed real weight can be absorbed
into the same kind of loss, even without sign assumptions. -/
theorem drop_small_loss
    (loss : (fun m => max 0 (w m - (c m + l m * delta))) =o[atTop] (fun m => (n m : ℝ)))
    (small : l =o[atTop] (fun m => (n m : ℝ))) :
    (fun m => max 0 (w m - c m)) =o[atTop] (fun m => (n m : ℝ)) := by
  refine IsLittleO.of_bound fun ε he => ?_
  filter_upwards [(loss.add (small.const_mul_left delta).norm_left).bound he] with m hm
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  apply max_le (mul_nonneg he.le (norm_nonneg _))
  rw [Real.norm_of_nonneg (add_nonneg (le_max_left _ _) (norm_nonneg _)),
    Real.norm_eq_abs] at hm
  linarith [le_max_right (0 : ℝ) (w m - (c m + l m * delta)), le_abs_self (delta * l m)]

#print axioms loss_of_no_gap
#print axioms drop_small_loss
end ATG.Precision
