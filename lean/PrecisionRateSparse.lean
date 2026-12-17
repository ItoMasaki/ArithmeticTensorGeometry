import PrecisionRateLog
import PrecisionRateCode
import PrecisionRateAmplify

/-! A full-support branch can store all the selector and branch information.
A single other branch marks the header length. Consequently arbitrarily
large good budgets, with no selector, recover the exact log-sum price. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset

theorem sparse_amortize {P T D δ : ℝ} (hp : 0 ≤ P) (hd : 0 < δ)
    (estimate : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ r : ℕ, 0 < r → (r:ℝ)*P + D ≤ (n:ℝ)*δ → (r:ℝ)*T ≤ (1+ε)*((n:ℝ)*δ)) :
    T ≤ P := by
  by_contra! fail
  let U := (P+T)/2
  have hu : 0 < U := by unfold U; linarith
  have pu : P < U := by unfold U; linarith
  have ut : U < T := by unfold U; linarith
  let ε := (T-U)/(2*U)
  have he : 0 < ε := div_pos (sub_pos.mpr ut) (by positivity)
  have gap : 0 < T - (1+ε)*U := by
    have eq : ε*(2*U) = T-U := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨R,large⟩ := exists_nat_gt (max 0 ((1+ε)*(U+D)/(T-(1+ε)*U)))
  have pos : 0 < (R:ℝ) := (le_max_left _ _).trans_lt large
  obtain ⟨n,hn,h⟩ := estimate ε he ⌈((R:ℝ)*U+D)/δ⌉₊
  have fit : (R:ℝ)*U+D ≤ (n:ℝ)*δ :=
    (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  let r := ⌊((n:ℝ)*δ-D)/U⌋₊
  have le : R ≤ r := Nat.le_floor ((le_div_iff₀ hu).mpr (le_sub_iff_add_le.mpr fit))
  have rp : 0 < r := (show 0 < R by exact_mod_cast pos).trans_le le
  have room : (r:ℝ)*P + D ≤ (n:ℝ)*δ := by
    have flo := (le_div_iff₀ hu).mp
      (Nat.floor_le (show 0 ≤ ((n:ℝ)*δ-D)/U from div_nonneg
        (by nlinarith only [fit,mul_pos pos hu]) hu.le))
    exact add_le_of_le_sub_right ((mul_le_mul_of_nonneg_left pu.le (Nat.cast_nonneg r)).trans flo)
  have up : (n:ℝ)*δ-D < ((r:ℝ)+1)*U := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)
  have bad := (div_lt_iff₀ gap).mp (((le_max_right _ _).trans_lt large).trans_le
    (Nat.cast_le.mpr le))
  linarith only [h r rp room,bad,mul_lt_mul_of_pos_left up (show 0 < 1+ε by positivity)]

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype I] [Nonempty I]
    [DecidableEq I] {S : I → Finset ι} {w : I → ℝ} {δ : ℝ} {h d : I}

theorem SparseTest.log_of_marker (test : SparseTest S w δ)
    (hw : ∀ i, 0 < w i) (hp : 0 < δ) (full : S h = univ) (hh : w h = δ) (hd : d ≠ h) :
    LogTest S w δ := by
  intro t x k rel
  have nn := (peak_nonneg hw x).trans (sumPrice_peak_bounds w x hp).1
  apply sparse_amortize (D := 1+∑ i, w i) (by positivity) hp
  intro ε he N
  obtain ⟨n,hn,frontier⟩ := test ε he N
  refine ⟨n,hn,fun r hr fit => ?_⟩
  have cmp := rebatch_normalized hw hp full hh hd rel hr fit
  rw [← demand_repeat]
  exact (demand_test_iff_frontier S hw _ _ _).mpr frontier _ cmp

omit [Nonempty ι] in
/-- A singleton full-support menu already has the sharp bound with zero loss. -/
theorem log_of_singleton [Subsingleton I] (full : S h = univ) (hh : w h = δ)
    (hp : 0 < δ) [Nontrivial ι] : LogTest S w δ := by
  have eq : S = ATG.Lift.Full.sites ι I := funext fun i => by
    rw [Subsingleton.elim i h]; exact full
  have ew : w = fun _ => δ := funext fun i => by rw [Subsingleton.elim i h]; exact hh
  rw [eq,ew]
  have one : Fintype.card I = 1 := Fintype.card_eq_one_iff.mpr ⟨h,fun i => Subsingleton.elim _ _⟩
  have peak : PeakTest (ATG.Lift.Full.sites ι I) (fun _ => δ) δ 0 :=
    (full_peak_iff ι I hp).mpr (by simp [one])
  intro t x k rel
  rw [sumPrice_peak_singleton _ _ hp one]
  simpa using peak t x k rel

omit [Nonempty ι] in
theorem sparseTest_iff_logTest [Nontrivial ι] (hw : ∀ i, 0 < w i) (hp : 0 < δ)
    (full : S h = univ) (hh : w h = δ) : SparseTest S w δ ↔ LogTest S w δ := by
  refine ⟨fun test => ?_,fun test => (test.rate hw hp).sparse hw hp⟩
  cases subsingleton_or_nontrivial I with
  | inl inst => exact log_of_singleton full hh hp
  | inr inst =>
    obtain ⟨d,hd⟩ := exists_ne h
    exact test.log_of_marker hw hp full hh hd

omit [Nonempty ι] in
theorem peakRateTest_iff_logTest [Nontrivial ι] (hw : ∀ i, 0 < w i) (hp : 0 < δ)
    (full : S h = univ) (hh : w h = δ) : PeakRateTest S w δ ↔ LogTest S w δ :=
  ⟨fun test => (sparseTest_iff_logTest hw hp full hh).mp (test.sparse hw hp),
    fun test => test.rate hw hp⟩

#print axioms sparse_amortize
#print axioms SparseTest.log_of_marker
#print axioms log_of_singleton
#print axioms sparseTest_iff_logTest
#print axioms peakRateTest_iff_logTest
end ATG.Precision
