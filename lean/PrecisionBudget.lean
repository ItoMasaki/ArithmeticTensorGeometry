import PrecisionModel

/-! One scalar budget for any finite nonempty family of supports.
The selector is charged separately. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder Finset

variable {ι I : Type} [Fintype I] [Nonempty I]

def peakCost (w : I → ℝ) (x : I → ℕ) : ℝ :=
  univ.sup' univ_nonempty (fun i => (x i : ℝ) * w i)

/-- Used on strictly positive widths. -/
def budgetCaps (w : I → ℝ) (B : ℝ) (i : I) : ℕ := ⌊B / w i⌋₊

def demandCost (w : I → ℝ) (t : I → ℕ) : ℝ :=
  ∑ i, (t i : ℝ) * w i

variable {w : I → ℝ}

theorem peak_at (w : I → ℝ) (x : I → ℕ) :
    ∃ i, peakCost w x = (x i : ℝ) * w i := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun j => (x j : ℝ) * w j)
  exact ⟨i,hi⟩

theorem cost_le_peak (w : I → ℝ) (x : I → ℕ) (i : I) :
    (x i : ℝ) * w i ≤ peakCost w x :=
  le_sup' (fun j => (x j : ℝ) * w j) (mem_univ i)

theorem peak_nonneg (hw : ∀ i, 0 < w i) (x : I → ℕ) : 0 ≤ peakCost w x := by
  obtain ⟨i,hi⟩ := peak_at w x
  rw [hi]
  exact mul_nonneg (Nat.cast_nonneg _) (hw i).le

variable [Fintype ι] [DecidableEq ι] [DecidableEq I]

def PeakTest (S : I → Finset ι) (w : I → ℝ) (δ C : ℝ) : Prop :=
  ∀ t x k, target S t ≤ supply S x k →
    demandCost w t ≤ peakCost w x + C + (k : ℝ) * δ

def BudgetTest (S : I → Finset ι) (w : I → ℝ) (δ C : ℝ) : Prop :=
  ∀ (B : ℝ), 0 ≤ B → ∀ t k, target S t ≤ supply S (budgetCaps w B) k →
    demandCost w t ≤ B + C + (k : ℝ) * δ

/-- A uniform asymptotic bound. The additive term may depend on the
relative tolerance, but never on the capacities, demands or selector. -/
def PeakRateTest (S : I → Finset ι) (w : I → ℝ) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t x k, target S t ≤ supply S x k →
    demandCost w t ≤ (1+ε) * (peakCost w x + (k : ℝ) * δ) + C

variable {δ C : ℝ}

/-- The original comparison premise of high_precision_of_tests. -/
theorem peakTest_iff_branch (S : I → Finset ι) :
    PeakTest S w δ C ↔ ∀ t x k, target S t ≤ supply S x k →
      ∃ i, (∑ j, (t j : ℝ) * w j) ≤ (x i : ℝ) * w i + C + (k : ℝ) * δ := by
  constructor
  · intro test t x k rel
    obtain ⟨i,hi⟩ := peak_at w x
    exact ⟨i,by rw [← hi]; exact test t x k rel⟩
  intro test t x k rel
  obtain ⟨i,hi⟩ := test t x k rel
  exact hi.trans (add_le_add_right (add_le_add_right (cost_le_peak w x i) _) _)

theorem PeakTest.rate {S : I → Finset ι} (test : PeakTest S w δ C)
    (hw : ∀ i, 0 < w i) (hp : 0 < δ) : PeakRateTest S w δ := by
  intro ε he
  refine ⟨C,fun t x k rel => ?_⟩
  have cost := add_nonneg (peak_nonneg hw x) (mul_nonneg (Nat.cast_nonneg k) hp.le)
  linarith only [test t x k rel,mul_nonneg he.le cost]

#print axioms peak_at
#print axioms cost_le_peak
#print axioms peak_nonneg
#print axioms peakTest_iff_branch
#print axioms PeakTest.rate
end ATG.Precision
