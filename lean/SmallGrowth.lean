import SmallCount
import Mathlib.Data.Nat.Log

/-! Solving the binary image count for the codimension. Grouping the
s input bits into r groups gives a bound independent of the number
of ambient coordinates. -/
namespace ATG.Slices

private theorem linear_pow (p : ℕ) : 2*p ≤ 2^p := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [pow_succ]
    cases p with
    | zero => decide
    | succ p => omega

/-- The binary image count forces a codimension at most linear in
the row count times twice the height plus the bit cost of the row count. -/
theorem count_growth (s r h : ℕ) (count : 2^s ≤ (s * 2^(2*h) + 1)^r) :
    s ≤ 2 * r * (2*h + Nat.clog 2 r + 1) := by
  by_cases hz : r = 0
  · rw [hz,pow_zero] at count
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^s ≤ 2^0 from count)).trans (Nat.zero_le _)
  have hr : 0 < r := Nat.pos_of_ne_zero hz
  let m := s / r
  let k := 2*h + Nat.clog 2 r
  have upper : 2^m ≤ (m+1) * 2^k := by
    calc
      2^m ≤ s * 2^(2*h) + 1 := by
        apply (Nat.pow_le_pow_iff_left hz).mp
        rw [← pow_mul]
        exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self s r)).trans count
      _ ≤ (m+1) * r * 2^(2*h) := by
        have lt : s < (m+1) * r := by
          rw [add_mul,one_mul]
          exact Nat.lt_div_mul_add hr
        exact Nat.mul_lt_mul_of_pos_right lt (by positivity)
      _ ≤ (m+1) * 2^k := by
        rw [mul_assoc,show k = Nat.clog 2 r + 2*h from Nat.add_comm _ _,pow_add]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) r))
  have small : m < 2*(k+1) := by
    by_contra! large
    have lt : m+1 < 2^(m-k) := lt_of_lt_of_le (by omega) (linear_pow _)
    have bad := Nat.mul_lt_mul_of_pos_right lt (show 0 < 2^k by positivity)
    rw [← pow_add,Nat.sub_add_cancel (by omega : k ≤ m)] at bad
    exact (not_lt_of_ge upper) bad
  calc
    s ≤ (m+1) * r := by
      rw [add_mul,one_mul]
      exact (Nat.lt_div_mul_add hr).le
    _ ≤ 2*(k+1) * r := Nat.mul_le_mul_right _ small
    _ = _ := by rw [mul_right_comm]

/-- At height zero, annihilating one vector loses at most one
dimension, irrespective of the size of the alphabet. -/
theorem smallCodim_single {D : Type} [Fintype D] (f : Unit → D → ℚ)
    (hf : ∀ a, ATG.ModOrder.Height 0 (f () a)) : smallCodim f ≤ 1 := by
  have count := smallCodim_count f 0 (fun _ => hf)
  simp only [Fintype.card_unit, pow_one, mul_zero, pow_zero, mul_one] at count
  have bound := (linear_pow _).trans count
  omega

#print axioms smallCodim_single
#print axioms count_growth
end ATG.Slices
