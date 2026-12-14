import CompareRawPower
import CompareRing

/-! The cardinality of a finite family of copies becomes a natural
coefficient and grouped powers become semiring powers. -/

namespace ATG.Ordinary
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]

theorem cls_pow (X : Raw ι K) (n : ℕ) : cls (X.tensorPow n) = cls X ^ n := by
  induction n with
  | zero => rw [cls_eq.mpr X.tensorPow_zero,cls_one,pow_zero]
  | succ n ih =>
    rw [cls_eq.mpr (X.tensorPow_succ n),cls_mul,ih,pow_succ']

private theorem cls_fin (X : Raw ι K) (n : ℕ) :
    cls (X.copies (Fin n)) = (n : Classes ι K) * cls X := by
  induction n with
  | zero => rw [cls_eq.mpr X.copies_zero,cls_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [cls_eq.mpr (X.copies_equiv (finSuccEquiv n)),cls_eq.mpr (X.copies_option (Fin n)),
      cls_add,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem cls_copies (X : Raw ι K) (J : Type) [Fintype J] :
    cls (X.copies J) = (Fintype.card J : Classes ι K) * cls X := by
  rw [cls_eq.mpr (X.copies_equiv (Fintype.equivFin J)),cls_fin]

#print axioms cls_pow
#print axioms cls_copies
end ATG.Ordinary
