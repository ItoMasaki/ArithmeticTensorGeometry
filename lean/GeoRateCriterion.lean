import GeoRateReduceInteger
import PrecisionRateSparse
import PrecisionRebatchLog
import GeoThreeTarget

/-! For every finite site set there is a single normalized test with no
selector, at distinct integer placements only. It is equivalent both to
the universal rate statement and to the universal logarithmic inequality.
The latter implication uses replicated menus with a full-support branch. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- Logarithmic target comparison for all positive menus on these sites. -/
def HilbertMenuLog (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
    (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p : ι → F),
    (∀ i, 0 < hilbertWidth (S i) (hs i) p) → 0 < hilbertWidth univ univ_nonempty p →
    LogTest S (fun i => hilbertWidth (S i) (hs i) p) (hilbertWidth univ univ_nonempty p)

theorem hilbertMenuRate_iff_log (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    HilbertMenuRate ι ↔ HilbertMenuLog ι := by
  constructor
  · intro rate I _ _ _ S hs F _ _ p hw hp
    apply Replicate.exact_of_replicas _ _ _ hp
    intro b
    let T := Replicate.supports S b
    let w := Replicate.weights (fun i => hilbertWidth (S i) (hs i) p)
      (hilbertWidth univ univ_nonempty p) b
    have ht (i) : (T i).Nonempty := by
      cases i with
      | none => exact univ_nonempty
      | some a => exact hs a.2
    have eq : (fun i => hilbertWidth (T i) (ht i) p) = w := by
      funext i
      cases i <;> rfl
    have pos (i) : 0 < w i := by
      cases i with
      | none => exact hp
      | some a => exact hw a.2
    have valid := rate (Replicate.Menu I b) T ht F p (fun i => (pos i).trans_eq (congrFun eq i).symm) hp
    rw [eq] at valid
    exact (peakRateTest_iff_logTest (S := T) (h := none) pos hp rfl rfl).mp valid
  · intro exactTest I _ _ _ S hs F _ _ p hw hp
    exact (exactTest I S hs F p hw hp).rate hw hp

def IntegerMenuSparse (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] : Prop :=
  ∀ d ≤ Fintype.card ι - 1, ∀ z : ι → Fin d → ℤ,
    Function.Injective (integerPlacement z) →
    SparseTest (fullMenu ι) (menuWidth (integerPlacement z))
      (hilbertWidth univ univ_nonempty (integerPlacement z))

theorem hilbertMenuRate_iff_sparse (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    HilbertMenuRate ι ↔ IntegerMenuSparse ι := by
  rw [hilbertMenuRate_iff_integerMenuFrontier]
  constructor
  · intro test d hd z inj
    have hw := menuWidth_pos inj
    have hp : 0 < hilbertWidth univ univ_nonempty (integerPlacement z) := hw (fullLabel ι)
    exact ((peakRateTest_iff_frontier hw hp).mpr (test d hd z inj)).sparse hw hp
  intro test d hd z inj
  have hw := menuWidth_pos inj
  have hp : 0 < hilbertWidth univ univ_nonempty (integerPlacement z) := hw (fullLabel ι)
  have logTest := (sparseTest_iff_logTest (S := fullMenu ι) (h := fullLabel ι)
    hw hp rfl rfl).mp (test d hd z inj)
  exact (peakRateTest_iff_frontier hw hp).mp (logTest.rate hw hp)

theorem hilbertMenuLog_iff_sparse (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    HilbertMenuLog ι ↔ IntegerMenuSparse ι := by
  rw [← hilbertMenuRate_iff_log,hilbertMenuRate_iff_sparse]

/-- A failure admits a fixed integer table and a fixed positive error
with an actual minimal violating demand at every sufficiently large budget. -/
theorem not_hilbertMenuRate_iff :
    ¬ HilbertMenuRate ι ↔
    ∃ d ≤ Fintype.card ι - 1, ∃ z : ι → Fin d → ℤ, Function.Injective (integerPlacement z) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ t,
        let p := integerPlacement z
        let B := (n:ℝ) * hilbertWidth univ univ_nonempty p
        MinimalExcess (menuWidth p) ((1+ε)*B) t ∧
          target (fullMenu ι) t ≤ supply (fullMenu ι) (budgetCaps (menuWidth p) B) 0 := by
  rw [hilbertMenuRate_iff_sparse,IntegerMenuSparse]
  unfold SparseTest
  push_neg
  rfl

theorem integerMenuSparse_small (small : Fintype.card ι ≤ 3) : IntegerMenuSparse ι := by
  apply (hilbertMenuLog_iff_sparse ι).mp
  intro I _ _ _ S hs F _ _ p _ _
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  simp only [← w]
  exact three_target P S small

#print axioms hilbertMenuRate_iff_log
#print axioms hilbertMenuRate_iff_sparse
#print axioms hilbertMenuLog_iff_sparse
#print axioms not_hilbertMenuRate_iff
#print axioms integerMenuSparse_small
end ATG.Geo
