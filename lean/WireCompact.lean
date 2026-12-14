import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Lattice.Fold

/-! Compactness gives a finite test and an integer penalty.
The compact parameter space need not be metrizable or sequentially compact. -/

namespace ATG.Wire
open Finset

/-- If the value bound holds on the common zero-loss locus, then a finite
extension of any seed and finitely many copies of its test suffice with
arbitrarily small positive slack. Both the constraints and the loss may
vary with the finite point set. -/
theorem finite_penalty {X E : Type} [TopologicalSpace X] {K : Set X}
    (compact : IsCompact K) (ok : Finset E → Set X)
    (closed : ∀ U, IsClosed (ok U)) (mono : ∀ U V, U ⊆ V → ok V ⊆ ok U)
    (loss : Finset E → X → ℝ) (lc : ∀ U, Continuous (loss U))
    (ln : ∀ U x, x ∈ K → x ∈ ok U → 0 ≤ loss U x)
    (lm : ∀ U V, U ⊆ V → ∀ x, x ∈ K → x ∈ ok V → loss U x ≤ loss V x)
    (value : X → ℝ) (vc : Continuous value) {b b' : ℝ} (gap : b < b')
    (flat : ∀ x ∈ K, (∀ U, x ∈ ok U) → (∀ U, loss U x = 0) → value x ≤ b)
    (seed : Finset E) :
    ∃ U : Finset E, seed ⊆ U ∧ ∃ n : ℕ, ∀ x ∈ K, x ∈ ok U → value x ≤ b' + n * loss U x := by
  classical
  by_contra! fail
  let bad := fun i : Finset E × ℕ => ok i.1 ∩ {x | b' + i.2 * loss i.1 x ≤ value x}
  have hclosed (i) : IsClosed (bad i) :=
    (closed i.1).inter (isClosed_le (continuous_const.add (continuous_const.mul (lc i.1))) vc)
  have finite_bad (u : Finset (Finset E × ℕ)) : (K ∩ ⋂ i ∈ u, bad i).Nonempty := by
    let U := seed ∪ u.sup Prod.fst
    let n := u.sup Prod.snd
    obtain ⟨x,hx,okx,viol⟩ := fail U subset_union_left n
    refine ⟨x,hx,Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    have sub : i.1 ⊆ U := (le_sup (f := Prod.fst) hi).trans subset_union_right
    have le : i.2 ≤ n := le_sup (f := Prod.snd) hi
    have valid : x ∈ ok i.1 := mono i.1 U sub okx
    refine ⟨valid, le_trans (add_le_add le_rfl ?_) viol.le⟩
    exact mul_le_mul (Nat.cast_le.mpr le) (lm _ _ sub x hx okx) (ln _ x hx valid)
      (Nat.cast_nonneg _)
  obtain ⟨x,hx,all⟩ := compact.inter_iInter_nonempty bad hclosed finite_bad
  have test (U : Finset E) (n : ℕ) : x ∈ ok U ∧ b' + n * loss U x ≤ value x :=
    Set.mem_iInter.mp all (U,n)
  have valid (U) := (test U 0).1
  have zero (U) : loss U x = 0 := by
    refine (ln U x hx (valid U)).eq_or_lt.elim Eq.symm ?_
    intro pos
    obtain ⟨n,hn⟩ := exists_nat_gt ((value x - b') / loss U x)
    have lt := (div_lt_iff₀ pos).mp hn
    exact False.elim ((not_lt_of_ge (test U n).2) (sub_lt_iff_lt_add'.mp lt))
  have high : b' ≤ value x := by simpa using (test seed 0).2
  exact not_le_of_gt gap (high.trans (flat x hx valid zero))

#print axioms finite_penalty
end ATG.Wire
