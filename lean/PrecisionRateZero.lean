import PrecisionRateSparse

/-! No selector is needed on the input side of this sufficient
condition. The constant can depend on the family and placement. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    [DecidableEq I] {S : I → Finset ι} {w : I → ℝ} {δ C : ℝ}

def ZeroSelectorBound (S : I → Finset ι) (w : I → ℝ) (C : ℝ) : Prop :=
  ∀ t x, target S t ≤ supply S x 0 → demandCost w t ≤ peakCost w x + C

theorem ZeroSelectorBound.sparse (test : ZeroSelectorBound S w C)
    (hw : ∀ i, 0 < w i) (hp : 0 < δ) : SparseTest S w δ := by
  intro ε he N
  let n := max N ⌈C / (ε * δ)⌉₊
  have room : C ≤ (n:ℝ)*(ε*δ) :=
    (div_le_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨n,le_max_left _ _,fun t bad rel => (not_le.mpr bad.1) ?_⟩
  refine (test t _ rel).trans ?_
  have cap : peakCost w (budgetCaps w ((n:ℝ)*δ)) ≤ (n:ℝ)*δ :=
    budgetCaps_peak_le hw (by positivity)
  linarith only [room,cap]

variable [Nonempty ι]

theorem PeakRateTest.zero (test : PeakRateTest S w δ)
    (hw : ∀ i, 0 < w i) (hp : 0 < δ) :
    ZeroSelectorBound S w (δ * bits (Fintype.card I)) := by
  intro t x rel
  simpa using test.peak hw hp t x 0 rel

omit [Nonempty ι] in
theorem peakRateTest_iff_zero [Nontrivial ι] {h : I} (hw : ∀ i, 0 < w i) (hp : 0 < δ)
    (full : S h = univ) (hh : w h = δ) :
    PeakRateTest S w δ ↔ ∃ C, ZeroSelectorBound S w C := by
  refine ⟨fun test => ⟨_,test.zero hw hp⟩,?_⟩
  rintro ⟨C,test⟩
  exact ((sparseTest_iff_logTest hw hp full hh).mp (test.sparse hw hp)).rate hw hp

/-- A single normalized violation suffices. The budget is attained at
an integer multiple of one width and the demand can be taken minimal. -/
theorem not_peakRateTest_iff_fixed (hw : ∀ i, 0 < w i) (hp : 0 < δ) :
    ¬ PeakRateTest S w δ ↔ ∃ (i : I) (m k : ℕ) (t : I → ℕ),
      MinimalExcess w ((m:ℝ) * w i + δ * bits (Fintype.card I) + (k:ℝ)*δ) t ∧
        target S t ≤ supply S (budgetCaps w ((m:ℝ)*w i)) k := by
  rw [peakRateTest_iff_fixed hw hp,budgetTest_iff_frontier hw]
  push_neg
  rfl

#print axioms ZeroSelectorBound.sparse
#print axioms PeakRateTest.zero
#print axioms peakRateTest_iff_zero
#print axioms not_peakRateTest_iff_fixed
end ATG.Precision
