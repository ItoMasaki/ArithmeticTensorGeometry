import LiftObstruction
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

private abbrev bit := target (sites Bool) (fun _ => 1)

private def shrink (n : ℕ) : Data ℝ (Axis bit.axis n) :=
  fun u => (power bit.entries n u : ℝ) - ((2:ℝ)^(n*n))⁻¹

private theorem shrink_zero (n : ℕ) : mark (shrink n) = 0 := by
  funext u
  have hx (z) : Height 0 (bit.entries z) := by
    unfold bit
    rw [target_entry]
    split
    · exact Height.one _
    · exact Height.zero _
  have bound := Height.prod fun i : Fin n => hx (fun l => u l i)
  have le : (power bit.entries n u : ℝ) ≤ 1 := by
    have le' : power bit.entries n u ≤ 1 :=
      (le_abs_self _).trans (by simpa [power] using bound.1)
    exact_mod_cast le'
  have lt : shrink n u < 1 := (sub_lt_self _ (by positivity)).trans_le le
  exact if_neg lt.ne

theorem marked_fails : ¬ DiagonalLift markedSpectrum false 2 := by
  intro lift
  apply bit_not_singleton
  refine lift (fun _ => 1) (fun _ => 0) 0 id (fun _ => 0)
    shrink tendsto_id (fun _ => rfl) (by simp) ?_ ?_
  · refine Eventually.of_forall fun n _ => ?_
    simp [markedSpectrum,shrink_zero,mark_supply,supply_rank_over]
    exact Matrix.rank_zero
  · intro q
    filter_upwards [eventually_ge_atTop q] with n hn
    intro u
    change ‖(power bit.entries n u : ℝ) - shrink n u‖ ≤ ((2:ℝ)^(q*n))⁻¹
    rw [shrink,sub_sub_cancel,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n hn))

#print axioms markedSpectrum
#print axioms marked_fails
end ATG.Lift.Pair
