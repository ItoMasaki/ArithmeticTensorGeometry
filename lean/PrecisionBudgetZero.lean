import PrecisionBudget
import GeoSupplyMono

/-! A zero-width branch can carry arbitrarily many bits without changing
the peak. One extra integer suffices for all such branches together.
These comparison statements do not relax the positivity assumptions of
the ordinary spectral argument. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset

variable {I ι : Type} {w : I → ℝ}

/-- The common free cap Z is used only on branches of width zero. -/
def freeBudgetCaps (w : I → ℝ) (B : ℝ) (Z : ℕ) (i : I) : ℕ :=
  if w i = 0 then Z else budgetCaps w B i

/-- Each fixed capacity vector misses another vector at peak zero when
some width vanishes. This concerns coordinatewise domination. -/
theorem no_greatest_free_cap [Fintype I] [Nonempty I] {i : I} (hi : w i = 0)
    (y : I → ℕ) : ∃ x, peakCost w x = 0 ∧ ¬ x ≤ y := by
  classical
  let x (j : I) := if j = i then y i + 1 else 0
  refine ⟨x, ?_, fun h => ?_⟩
  · have zero (j : I) : (x j : ℝ) * w j = 0 := by
      by_cases hj : j = i <;> simp [x,hj,hi]
    exact le_antisymm (sup'_le _ _ (fun j _ => (zero j).le))
      ((zero i).ge.trans (le_sup' (fun j => (x j : ℝ) * w j) (mem_univ i)))
  · simpa [x] using h i

variable [Fintype I] [Nonempty I]

theorem freeBudgetCaps_cost_le (hw : ∀ i, 0 ≤ w i) {B : ℝ} (hB : 0 ≤ B) (Z : ℕ) :
    peakCost w (freeBudgetCaps w B Z) ≤ B := by
  refine sup'_le _ _ fun i _ => ?_
  rcases (hw i).eq_or_lt with hi|hi
  · simpa only [← hi,mul_zero] using hB
  rw [freeBudgetCaps,if_neg hi.ne',budgetCaps]
  exact (le_div_iff₀ hi).mp (Nat.floor_le (div_nonneg hB hi.le))

/-- Only the zero-width coordinates contribute to the additional cap. -/
def zeroBranchCap (w : I → ℝ) (x : I → ℕ) : ℕ :=
  univ.sup fun i => if w i = 0 then x i else 0

theorem le_freeBudgetCaps (hw : ∀ i, 0 ≤ w i) (x : I → ℕ) :
    x ≤ freeBudgetCaps w (peakCost w x) (zeroBranchCap w x) := by
  intro i
  rw [freeBudgetCaps]
  split
  · rename_i hi
    simpa only [hi,if_true] using
      (le_sup (f := fun j => if w j = 0 then x j else 0) (mem_univ i))
  · rename_i hi
    exact Nat.le_floor ((le_div_iff₀ (lt_of_le_of_ne (hw i) (Ne.symm hi))).mpr
      (le_sup' (fun j => (x j : ℝ) * w j) (mem_univ i)))

private theorem free_peak_nonneg (hw : ∀ i, 0 ≤ w i) (x : I → ℕ) :
    0 ≤ peakCost w x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (mul_nonneg (Nat.cast_nonneg (x i)) (hw i)).trans
    (le_sup' (fun j => (x j : ℝ) * w j) (mem_univ i))

theorem peakCost_freeBudgetCaps (hw : ∀ i, 0 ≤ w i) (x : I → ℕ) :
    peakCost w (freeBudgetCaps w (peakCost w x) (zeroBranchCap w x)) = peakCost w x := by
  refine le_antisymm (freeBudgetCaps_cost_le hw (free_peak_nonneg hw x) _) ?_
  refine sup'_le _ _ fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_freeBudgetCaps hw x i)) (hw i)).trans
    (le_sup' (fun j => (freeBudgetCaps w (peakCost w x) (zeroBranchCap w x) j : ℝ) * w j)
      (mem_univ i))

variable [Fintype ι] [DecidableEq ι] [DecidableEq I]

def FreeBudgetTest (S : I → Finset ι) (w : I → ℝ) (δ C : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ (Z : ℕ) t k, target S t ≤ supply S (freeBudgetCaps w B Z) k →
    demandCost w t ≤ B + C + (k : ℝ) * δ

theorem peakTest_iff_freeBudgetTest (S : I → Finset ι) (hw : ∀ i, 0 ≤ w i) (δ C : ℝ) :
    PeakTest S w δ C ↔ FreeBudgetTest S w δ C := by
  constructor
  · intro test B hB Z t k rel
    exact (test t _ k rel).trans (add_le_add_right
      (add_le_add_right (freeBudgetCaps_cost_le hw hB Z) _) _)
  intro test t x k rel
  exact test _ (free_peak_nonneg hw x) (zeroBranchCap w x) t k
    (rel.trans (Geo.supply_bits_mono S _ _ k (le_freeBudgetCaps hw x)))

#print axioms no_greatest_free_cap
#print axioms freeBudgetCaps_cost_le
#print axioms le_freeBudgetCaps
#print axioms peakCost_freeBudgetCaps
#print axioms peakTest_iff_freeBudgetTest
end ATG.Precision
