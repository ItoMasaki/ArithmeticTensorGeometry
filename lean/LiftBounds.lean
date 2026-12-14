import LiftOrdinary

/-! High-precision diagonal estimates derived from the ordinary strict
comparison property. On a linear grid the low term eventually vanishes
at any required rate, before extracting the smaller target alphabets. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Filter Asymptotics

variable {ι I K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [DecidableEq I] [Nonempty I] [RCLike K]
    {S : I → Finset ι} {O : Spectrum S K} {width : I → ℝ} {delta : ℝ}
    {n h : ℕ → ℕ} {d : ℕ → I → ℕ} {c : ℕ → ℝ}
    {Y : ∀ m, Data K (labels S (d m)).axis} {D : ℕ}

theorem ordinary_bound (M : Flat S width delta) (sc : SpectralComparison O)
    (hw : ∀ i, 0 < width i) (hdelta : 0 < delta)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound O width (Y m) (c m))
    (err : ∀ r : ℝ, 0 < r → ∀ᶠ m in atTop, ∀ u,
      ‖((labels S (d m)).entries u : K) - Y m u‖ ≤ Real.exp (-r * n m)) :
    (fun m => max 0 ((∑ i, bits (d m i) * width i) - c m))
      =o[atTop] (fun m => (n m : ℝ)) :=
  ordinary M (ordinary_lift sc 2) hw hdelta grow hd growth hc bound err

private theorem zero_grid_lift (sc : SpectralComparison O) :
    LiftOn O true false 2 (fun _ => 0) := by
  intro _ _ t x k b Z grow off _ tests err
  rw [off rfl]
  exact linear_grid_lift sc le_rfl (dvd_refl 2) t x b (fun _ => 0) Z grow
    ⟨0,Eventually.of_forall fun _ => Nat.zero_le _⟩ tests err

/-- The original denominator is controlled at the original length. Shrinking
the low term to zero at that length avoids any need to compare the new
subsequence's block lengths to the old lengths from below. -/
theorem linear_grid_bound (M : Flat S width delta) (sc : SpectralComparison O)
    (hw : ∀ i, 0 < width i) (hdelta : 0 < delta) (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound O width (Y m) (c m))
    (linear : ∃ H : ℕ, ∀ᶠ m in atTop, h m ≤ H * n m)
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise true D (h m) (q * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * width i) - c m))
      =o[atTop] (fun m => (n m : ℝ)) := by
  obtain ⟨H,hH⟩ := linear
  have binary : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise true 2 0 (q * n m)
      ((labels S (d m)).entries u) (Y m u) := by
    intro q
    filter_upwards [grow.eventually_gt_atTop 0,hH,err (q+H+1)] with m pos le small
    intro u
    have room : h m < (q+H+1)*n m := by rw [add_mul,add_mul,one_mul]; omega
    have int : ∃ z : ℤ, (labels S (d m)).entries u = z := by
      classical
      simp only [labels]
      split
      · exact ⟨1,by simp⟩
      · exact ⟨0,by simp⟩
    obtain ⟨z,hz⟩ := (grid_exact base even room
      (Nat.mul_le_mul_right (n m) (show q ≤ q+H+1 by omega)) int (small u)).2
    refine ⟨z,0,?_,by rw [norm_zero]; positivity,0,by simp⟩
    rw [add_zero]
    exact sub_eq_iff_eq_add'.mp hz
  simpa only [charge, Bool.false_eq_true, if_false, zero_mul, add_zero] using
    high_precision_on M (zero_grid_lift sc) hw hdelta le_rfl grow hd growth hc bound binary

/-- The same bound with the real accuracy rate and rounded high exponent
in the paper. There is no magnitude restriction on the high term. -/
theorem linear_grid_rated (M : Flat S width delta) (sc : SpectralComparison O)
    (hw : ∀ i, 0 < width i) (hdelta : 0 < delta) (base : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto n atTop atTop) (hd : ∀ m i, 0 < d m i)
    (growth : (fun m => ∑ i, bits (d m i)) =O[atTop] (fun m => (n m : ℝ)))
    (hc : ∀ m, 0 ≤ c m) (bound : ∀ m, SpectralBound O width (Y m) (c m))
    (linear : ∃ H : ℕ, ∀ᶠ m in atTop, h m ≤ H * n m)
    {rate : ℕ → ℝ} (fast : Tendsto rate atTop atTop)
    (err : ∀ᶠ m in atTop, ∀ u, RatedNoise true D (h m) (rate m * n m)
      ((labels S (d m)).entries u) (Y m u)) :
    (fun m => max 0 ((∑ i, bits (d m i) * width i) - c m))
      =o[atTop] (fun m => (n m : ℝ)) :=
  linear_grid_bound M sc hw hdelta base even grow hd growth hc bound linear
    (RatedNoise.eventually_noise (Y := fun m => (labels S (d m)).entries) base fast err)

#print axioms ordinary_bound
#print axioms linear_grid_bound
#print axioms linear_grid_rated
end ATG.Lift
