import SmallGrowth

/-! Two explicit bounds for the real codimension of the span of ternary
annihilators. The first uses the alphabet size, the second only the
number of factors and their common height. -/
namespace ATG.Slices
open ATG.ModOrder

/-- A uniform loss bound for an axis of size d and r one-variable factors. -/
def codimBound (d r h : ℕ) : ℕ :=
  min (r * (2*h + Nat.clog 2 (d+1))) (2*r * (2*h + Nat.clog 2 r + 1))

theorem codimBound_le (d r h : ℕ) :
    codimBound d r h ≤ r * (2*h + Nat.clog 2 d + 1) := by
  refine (min_le_left _ _).trans (Nat.mul_le_mul_left _ ?_)
  rw [add_assoc]
  apply Nat.add_le_add_left
  rw [← Nat.le_pow_iff_clog_le (by decide : 1 < 2),pow_succ]
  have hd := Nat.le_pow_clog (by decide : 1 < 2) d
  have pos : 0 < 2 ^ Nat.clog 2 d := by positivity
  omega

variable {D J : Type} [Fintype D] [Fintype J]
  (f : J → D → ℚ) (h : ℕ) (hf : ∀ j a, Height h (f j a))

include hf

theorem smallCodim_le :
    smallCodim f ≤ codimBound (Fintype.card D) (Fintype.card J) h := by
  have count := smallCodim_count f h hf
  refine le_min ?_ (count_growth _ _ _ count)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.mul_comm (Fintype.card J),pow_mul]
  refine count.trans (Nat.pow_le_pow_left ?_ _)
  have hd : smallCodim f ≤ Fintype.card D := by
    exact (Nat.le_add_right _ _).trans_eq (smallCodim_add f)
  calc
    _ ≤ (Fintype.card D + 1) * 2^(2*h) := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hd) (Nat.one_le_pow _ _ (by decide))
    _ ≤ 2^(2*h + Nat.clog 2 (Fintype.card D + 1)) := by
      rw [pow_add,mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

theorem smallCodim_le_bits :
    smallCodim f ≤ Fintype.card J * (2*h + Nat.clog 2 (Fintype.card D) + 1) :=
  (smallCodim_le f h hf).trans (codimBound_le _ _ _)

theorem smallCodim_le_rows :
    smallCodim f ≤ 2 * Fintype.card J * (2*h + Nat.clog 2 (Fintype.card J) + 1) :=
  (smallCodim_le f h hf).trans (min_le_right _ _)

#print axioms codimBound_le
#print axioms smallCodim_le
#print axioms smallCodim_le_bits
#print axioms smallCodim_le_rows
end ATG.Slices
