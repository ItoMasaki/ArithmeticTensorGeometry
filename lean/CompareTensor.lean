import CompareStrict
import CompareCompact
import CompareNatural

/-! Spectral comparison for actual finite tensors over an arbitrary
field. The quantifier ranges over *all* monotone unital semiring
homomorphisms on tensors up to mutual restriction. -/
noncomputable section
namespace ATG.Ordinary
open ATG.Strassen

abbrev Points (ι K : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K] :=
  Point (fun a b : Classes ι K => a ≤ b)

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field K]

theorem points_nonempty : Nonempty (Points ι K) :=
  has_point laws cast_ne_zero nat_order

/-- Pointwise compactness on tensor classes. -/
theorem points_compact :
    IsCompact (Set.range fun f : Points ι K => (f.val : Classes ι K → ℝ)) :=
  compact laws

/-- Pointwise compactness also on the original coordinate tensors. -/
theorem compact_on_tensors :
    IsCompact (Set.range fun f : Points ι K => fun X : Raw ι K => f.val (cls X)) := by
  let e : (Classes ι K → ℝ) → Raw ι K → ℝ := fun g X => g (cls X)
  have cont : Continuous e := continuous_pi fun X => continuous_apply (cls X)
  rw [show (fun f : Points ι K => fun X : Raw ι K => f.val (cls X)) =
    e ∘ (fun f : Points ι K => (f.val : Classes ι K → ℝ)) from rfl, Set.range_comp]
  exact points_compact.image cont

theorem strict_gap {X Y : Raw ι K}
    (lt : ∀ f : Points ι K, f.val (cls X) < f.val (cls Y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Points ι K, f.val (cls X) + ε ≤ f.val (cls Y) :=
  uniform_gap laws lt

/-- A single nonzero auxiliary tensor suffices. -/
theorem auxiliary {X Y : Raw ι K}
    (lt : ∀ f : Points ι K, f.val (cls X) < f.val (cls Y)) :
    ∃ Z : Raw ι K, Z.entry ≠ 0 ∧ (X*Z).Res (Y*Z) := by
  have nz : cls Y ≠ 0 := by
    obtain ⟨f⟩ := points_nonempty (ι := ι) (K := K)
    intro eq
    have h := lt f
    rw [eq,map_zero] at h
    exact (not_lt.mpr (f.nonneg laws _)) h
  obtain ⟨z,hz,h⟩ := catalyst laws cast_ne_zero nz lt
  obtain ⟨Z,rfl⟩ := cls_surj z
  refine ⟨Z,mt (cls_eq_zero Z).mpr hz,cls_le.mp ?_⟩
  rw [cls_mul,cls_mul]
  exact h

/-- For every power, a restriction of the direct sum of C copies.
The witness C is independent of n. The proof allows X = 0 as well. -/
theorem spectral_comparison {X Y : Raw ι K}
    (lt : ∀ f : Points ι K, f.val (cls X) < f.val (cls Y)) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ,
      (X.tensorPow n).Res ((Y.tensorPow n).copies (Fin C)) := by
  obtain ⟨Z,hz,h⟩ := auxiliary lt
  have order := cls_le.mpr h
  rw [cls_mul,cls_mul] at order
  have hz' : cls Z ≠ 0 := mt (cls_eq_zero Z).mp hz
  obtain ⟨C,powers⟩ := Cat.powers laws (a := cls X) (b := cls Y) ⟨cls Z,hz',order⟩
  have pos : 0 < C := by
    apply Nat.succ_le_iff.mp
    apply nat_order (K := K) (ι := ι)
    simpa using powers 0
  refine ⟨C,pos,fun n => cls_le.mp ?_⟩
  rw [cls_copies, Fintype.card_fin, cls_pow, cls_pow]
  exact powers n

#print axioms points_nonempty
#print axioms compact_on_tensors
#print axioms auxiliary
#print axioms spectral_comparison
end ATG.Ordinary
