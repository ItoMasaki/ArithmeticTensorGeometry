import CompareBase
import ComparePower
import CompareRawBounds

/-! The restriction order on ordinary tensor classes satisfies the
preorder axioms for comparison. Nonzero classes dominate the unit,
so products of nonzero classes and positive natural casts are nonzero. -/
namespace ATG.Ordinary
open ATG.ModOrder

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]

theorem cls_eq_zero (X : Raw ι K) : cls X = 0 ↔ X.entry = 0 := by
  rw [← cls_zero,cls_eq,X.res_zero_iff,and_iff_left X.zero_res]

instance classes_nontrivial : Nontrivial (Classes ι K) := by
  refine ⟨1,0,fun e => ?_⟩
  rw [← cls_one,cls_eq_zero] at e
  exact one_ne_zero (α := K) (congrFun e (fun _ => ()))

theorem laws : Strassen.Laws (fun a b : Classes ι K => a ≤ b) where
  refl := le_refl
  trans := le_trans
  add := classes_add
  mul := classes_mul
  zero a := by
    obtain ⟨X,rfl⟩ := cls_surj a
    rw [← cls_zero,cls_le]
    exact X.zero_res
  unit := by
    intro a nz
    obtain ⟨X,rfl⟩ := cls_surj a
    rw [← cls_one,cls_le]
    exact X.unit_res (mt (cls_eq_zero X).mpr nz)
  bound a := by
    obtain ⟨X,rfl⟩ := cls_surj a
    refine ⟨Fintype.card (Key X.axis),?_⟩
    have h := cls_le.mpr X.res_unit_copies
    rwa [cls_copies,cls_one,mul_one] at h

instance classes_no_zero_divisors : NoZeroDivisors (Classes ι K) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b eq
    by_contra! nz
    have le := laws.mul (laws.unit nz.1) (laws.unit nz.2)
    rw [one_mul,eq] at le
    exact one_ne_zero (le_antisymm le (laws.zero 1))

theorem cast_ne_zero (m : ℕ) (hm : m ≠ 0) : (m : Classes ι K) ≠ 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  intro eq
  rw [Nat.cast_succ] at eq
  have le := laws.add (laws.zero (n : Classes ι K)) (laws.refl 1)
  rw [zero_add,eq] at le
  exact one_ne_zero (le_antisymm le (laws.zero 1))

#print axioms cls_eq_zero
#print axioms classes_nontrivial
#print axioms laws
#print axioms classes_no_zero_divisors
#print axioms cast_ne_zero
end ATG.Ordinary
