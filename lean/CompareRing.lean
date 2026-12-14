import CompareRawAdd
import CompareDistrib

/-! Classes of tensors up to mutual restriction. The order descends
by transitivity. Compatibility of restriction with the two operations
makes the direct sum and tensor product well defined on classes. -/

noncomputable section
namespace ATG.Ordinary

private def mutualRes (ι K : Type) [Fintype ι] [DecidableEq ι] [Field K] :
    Setoid (Raw ι K) where
  r X Y := X.Res Y ∧ Y.Res X
  iseqv := {
    refl := fun X => ⟨Raw.Res.refl X, Raw.Res.refl X⟩
    symm := fun h => ⟨h.2,h.1⟩
    trans := fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩ }

/-- Ordinary tensor classes for a fixed finite, nonempty set of sites. -/
def Classes (ι K : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K] :=
  Quotient (mutualRes ι K)

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]

def cls (X : Raw ι K) : Classes ι K := Quotient.mk (mutualRes ι K) X

theorem cls_surj : Function.Surjective (cls (ι := ι) (K := K)) :=
  Quotient.mk_surjective

theorem cls_eq {X Y : Raw ι K} : cls X = cls Y ↔ X.Res Y ∧ Y.Res X :=
  Quotient.eq (r := mutualRes ι K)

instance : LE (Classes ι K) where
  le := Quotient.lift₂ (s₁ := mutualRes ι K) (s₂ := mutualRes ι K) Raw.Res
    fun _ _ _ _ h g => propext
      ⟨fun p => h.2.trans (p.trans g.1), fun p => h.1.trans (p.trans g.2)⟩

theorem cls_le {X Y : Raw ι K} : cls X ≤ cls Y ↔ X.Res Y := Iff.rfl

instance classesOrder : PartialOrder (Classes ι K) where
  le_refl a := by
    obtain ⟨X,rfl⟩ := cls_surj a
    exact cls_le.mpr (Raw.Res.refl X)
  le_trans a b c := by
    obtain ⟨X,rfl⟩ := cls_surj a
    obtain ⟨Y,rfl⟩ := cls_surj b
    obtain ⟨Z,rfl⟩ := cls_surj c
    exact fun xy yz => cls_le.mpr ((cls_le.mp xy).trans (cls_le.mp yz))
  le_antisymm a b := by
    obtain ⟨X,rfl⟩ := cls_surj a
    obtain ⟨Y,rfl⟩ := cls_surj b
    exact fun xy yx => cls_eq.mpr ⟨cls_le.mp xy,cls_le.mp yx⟩

instance : Zero (Classes ι K) := ⟨cls 0⟩
instance : One (Classes ι K) := ⟨cls 1⟩

instance : Add (Classes ι K) where
  add := Quotient.lift₂ (s₁ := mutualRes ι K) (s₂ := mutualRes ι K)
    (fun X Y => cls (X+Y)) fun _ _ _ _ h g => cls_eq.mpr ⟨h.1.add g.1,h.2.add g.2⟩

instance : Mul (Classes ι K) where
  mul := Quotient.lift₂ (s₁ := mutualRes ι K) (s₂ := mutualRes ι K)
    (fun X Y => cls (X*Y)) fun _ _ _ _ h g => cls_eq.mpr ⟨h.1.mul g.1,h.2.mul g.2⟩

@[simp] theorem cls_zero : cls (0 : Raw ι K) = 0 := rfl
@[simp] theorem cls_one : cls (1 : Raw ι K) = 1 := rfl
@[simp] theorem cls_add (X Y : Raw ι K) : cls (X+Y) = cls X + cls Y := rfl
@[simp] theorem cls_mul (X Y : Raw ι K) : cls (X*Y) = cls X * cls Y := rfl

theorem classes_add {a b c d : Classes ι K} (ab : a ≤ b) (cd : c ≤ d) : a+c ≤ b+d := by
  obtain ⟨X,rfl⟩ := cls_surj a
  obtain ⟨Y,rfl⟩ := cls_surj b
  obtain ⟨Z,rfl⟩ := cls_surj c
  obtain ⟨W,rfl⟩ := cls_surj d
  exact cls_le.mpr ((cls_le.mp ab).add (cls_le.mp cd))

theorem classes_mul {a b c d : Classes ι K} (ab : a ≤ b) (cd : c ≤ d) : a*c ≤ b*d := by
  obtain ⟨X,rfl⟩ := cls_surj a
  obtain ⟨Y,rfl⟩ := cls_surj b
  obtain ⟨Z,rfl⟩ := cls_surj c
  obtain ⟨W,rfl⟩ := cls_surj d
  exact cls_le.mpr ((cls_le.mp ab).mul (cls_le.mp cd))

private theorem add_swap (a b : Classes ι K) : a+b = b+a := by
  obtain ⟨X,rfl⟩ := cls_surj a
  obtain ⟨Y,rfl⟩ := cls_surj b
  exact cls_eq.mpr ⟨Raw.add_comm_res X Y,Raw.add_comm_res Y X⟩

private theorem mul_swap (a b : Classes ι K) : a*b = b*a := by
  obtain ⟨X,rfl⟩ := cls_surj a
  obtain ⟨Y,rfl⟩ := cls_surj b
  exact cls_eq.mpr ⟨Raw.mul_comm_res X Y,Raw.mul_comm_res Y X⟩

private theorem distribute (a b c : Classes ι K) : (a+b)*c = a*c + b*c := by
  obtain ⟨X,rfl⟩ := cls_surj a
  obtain ⟨Y,rfl⟩ := cls_surj b
  obtain ⟨Z,rfl⟩ := cls_surj c
  exact cls_eq.mpr (Raw.add_mul_res X Y Z)

instance classesSemiring : CommSemiring (Classes ι K) where
  nsmul := nsmulRec
  add_comm := add_swap
  mul_comm := mul_swap
  add_assoc a b c := by
    obtain ⟨X,rfl⟩ := cls_surj a
    obtain ⟨Y,rfl⟩ := cls_surj b
    obtain ⟨Z,rfl⟩ := cls_surj c
    exact cls_eq.mpr (Raw.add_assoc_res X Y Z)
  add_zero a := by
    obtain ⟨X,rfl⟩ := cls_surj a
    exact cls_eq.mpr (Raw.add_zero_res X)
  zero_add a := by
    obtain ⟨X,rfl⟩ := cls_surj a
    rw [add_swap]
    exact cls_eq.mpr (Raw.add_zero_res X)
  mul_assoc a b c := by
    obtain ⟨X,rfl⟩ := cls_surj a
    obtain ⟨Y,rfl⟩ := cls_surj b
    obtain ⟨Z,rfl⟩ := cls_surj c
    exact cls_eq.mpr (Raw.mul_assoc_res X Y Z)
  mul_one a := by
    obtain ⟨X,rfl⟩ := cls_surj a
    exact cls_eq.mpr (Raw.mul_one_res X)
  one_mul a := by
    obtain ⟨X,rfl⟩ := cls_surj a
    rw [mul_swap]
    exact cls_eq.mpr (Raw.mul_one_res X)
  mul_zero a := by
    obtain ⟨X,rfl⟩ := cls_surj a
    exact cls_eq.mpr (Raw.mul_zero_res X)
  zero_mul a := by
    obtain ⟨X,rfl⟩ := cls_surj a
    rw [mul_swap]
    exact cls_eq.mpr (Raw.mul_zero_res X)
  right_distrib := distribute
  left_distrib a b c := by rw [mul_swap,distribute,mul_swap b a,mul_swap c a]

#print axioms cls_surj
#print axioms cls_eq
#print axioms cls_le
#print axioms classesOrder
#print axioms classes_add
#print axioms classes_mul
#print axioms classesSemiring
end ATG.Ordinary
