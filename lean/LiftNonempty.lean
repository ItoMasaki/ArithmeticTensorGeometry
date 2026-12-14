import LiftFullOrder
import LiftSharedSpectrum

/-! Nonemptiness alone cannot repair the abstract evaluation interface.
Rank after testing exact equality to one respects coordinate selection
and agrees with rank on the prescribed binary data. Arbitrarily small
entrywise changes can nevertheless make this test vanish. This test
is not an ordinary spectral point of the preprint. -/
noncomputable section
namespace ATG.Lift.Pair
open ATG.ModOrder ATG.Precision ATG.Lift.Shared Matrix Filter

private def mark {A : Bool → Type} (Z : Data ℝ A) : Data ℝ A :=
  fun u => if Z u = 1 then 1 else 0

private theorem mark_target (t : Unit → ℕ) :
    mark (castData ℝ (target (sites Bool) t)) = castData ℝ (target (sites Bool) t) := by
  funext z
  unfold mark castData
  rw [target_entry]
  split <;> simp

private theorem mark_supply (x : Unit → ℕ) (k : ℕ) :
    mark (castData ℝ (supply (sites Bool) x k)) = castData ℝ (supply (sites Bool) x k) := by
  funext z
  unfold mark castData
  rw [supply_entry]
  split <;> simp

def markedSpectrum : Spectrum (sites Bool) ℝ where
  Point := Unit
  eval _ _ _ Z := (matrix true (mark Z)).rank
  select _ _ _ _ _ e Y := Nat.cast_le.mpr (matrix_select true e (mark Y))
  value _ _ := 2
  on_bit _ i := by cases i; simp [mark_target,target_rank_over]
  one_le _ _ := by norm_num
  nontrivial _ := ⟨(), by norm_num⟩
  on_sum _ x := by simp [mark_supply,supply_rank_over]

private abbrev diagonalTarget (t : ℕ) := target (sites Bool) (fun _ => t)

private def shrink (t D n : ℕ) : Data ℝ (Axis (diagonalTarget t).axis n) :=
  fun u => (power (diagonalTarget t).entries n u : ℝ) - ((D:ℝ)^(n*n))⁻¹

private theorem shrink_zero {D : ℕ} (hd : 2 ≤ D) (t n : ℕ) : mark (shrink t D n) = 0 := by
  funext u
  have hx (z) : Height 0 ((diagonalTarget t).entries z) := by
    unfold diagonalTarget
    rw [target_entry]
    split
    · exact Height.one _
    · exact Height.zero _
  have bound := Height.prod fun i : Fin n => hx (fun l => u l i)
  have le : (power (diagonalTarget t).entries n u : ℝ) ≤ 1 := by
    have le' : power (diagonalTarget t).entries n u ≤ 1 :=
      (le_abs_self _).trans (by simpa [power] using bound.1)
    exact_mod_cast le'
  have hD : 0 < D := by omega
  have lt : shrink t D n u < 1 := (sub_lt_self _ (by positivity)).trans_le le
  exact if_neg lt.ne

private theorem strict_shrink {D : ℕ} (hd : 2 ≤ D) (t n : ℕ) (p : markedSpectrum.Point) :
    markedSpectrum.eval p _ (shrink t D n) <
      markedSpectrum.eval p _ (castData ℝ (supply (sites Bool) (fun _ => 0) 0)) ^ n := by
  simp [markedSpectrum, shrink_zero hd, mark_supply, supply_rank_over]
  exact Matrix.rank_zero

theorem marked_fails : ¬ DiagonalLift markedSpectrum false 2 := by
  intro lift
  apply bit_not_singleton
  refine lift (fun _ => 1) (fun _ => 0) 0 id (fun _ => 0)
    (shrink 1 2) tendsto_id (fun _ => rfl) (by simp) ?_ ?_
  · exact Eventually.of_forall (strict_shrink (by decide : 2 ≤ 2) 1)
  · intro q
    filter_upwards [eventually_ge_atTop q] with n hn
    intro u
    change ‖(power (diagonalTarget 1).entries n u : ℝ) - shrink 1 2 n u‖ ≤ ((2:ℝ)^(q*n))⁻¹
    rw [shrink, sub_sub_cancel, Real.norm_eq_abs, abs_of_pos (by positivity)]
    push_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n hn))

private theorem room {n : ℕ} (hn : 6 ≤ n) : bits (2+n*n) < (n:ℝ)*1 := by
  have lt : 2+n*n < 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith
  rw [mul_one, bits, div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  have bound : ((2+n*n : ℕ) : ℝ) < 2^n := by exact_mod_cast lt
  simpa only [Real.log_pow] using Real.log_lt_log (by positivity) bound

theorem two_bits_not_one :
    ¬ target (sites Bool) (fun _ => 2) ≤ supply (sites Bool) (fun _ => 0) 1 := by
  change ¬ target (Full.sites Bool Unit) (fun _ => 2) ≤ supply (Full.sites Bool Unit) (fun _ => 0) 1
  rw [Full.le_iff]
  norm_num

/-- A single selector bit per power covers h = n² eventually. The
perturbation has exactly that denominator, with high error zero. -/
theorem marked_fails_grid {D : ℕ} (hd : 2 ≤ D) : ¬ DiagonalLift markedSpectrum true D := by
  intro lift
  apply two_bits_not_one
  refine lift (fun _ => 2) (fun _ => 0) 1 id (fun n => n*n)
    (shrink 2 D) tendsto_id (by simp) ?_ ?_ ?_
  · intro _
    filter_upwards [eventually_ge_atTop 6] with n hn
    simpa using room hn
  · exact Eventually.of_forall (strict_shrink hd 2)
  · intro q
    filter_upwards [eventually_ge_atTop q] with n hn
    intro u
    have base : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    have pos : (0:ℝ) < D := zero_lt_one.trans_le base
    refine ⟨0, ((D:ℝ)^(n*n))⁻¹, ?_, ?_, 1, ?_⟩
    · simp [shrink,diagonalTarget]
    · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ base (Nat.mul_le_mul_right n hn))
    · rw [mul_inv_cancel₀ (by positivity), Int.cast_one]

#print axioms markedSpectrum
#print axioms marked_fails
#print axioms two_bits_not_one
#print axioms marked_fails_grid
end ATG.Lift.Pair
