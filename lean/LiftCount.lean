import LiftCore

/-! Uniform rate budgets for the ordinary diagonal lift.
The error coordinates use at most one quarter of the copy exponent.
The subset choices, repeated approximants and fixed overhead share the rest. -/
namespace ATG.Lift

def cutoff (d r : ℕ) := 4*(d+1)*r

theorem cutoff_pos (d : ℕ) {r : ℕ} (hr : 0 < r) : 0 < cutoff d r := by
  unfold cutoff
  positivity

theorem copy_budget {n b r L w : ℕ} (d : ℕ) (hr : 0 < r) (hn : 4*r ≤ n)
    (hb : L+w ≤ b) :
    (2^(b + (d*n*(b / cutoff d r) + (L+b))) * 2^w)^r ≤ 2^(n*b) := by
  rw [← pow_add, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have coord : 4 * (d*n*(b / cutoff d r)) * r ≤ n*b := by
    calc
      _ = n * (4*d*r * (b / cutoff d r)) := by ring
      _ ≤ n * (cutoff d r * (b / cutoff d r)) := by
        have room : 4*d*r < cutoff d r :=
          Nat.mul_lt_mul_of_pos_right (show 4*d < 4*(d+1) by omega) hr
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ room.le)
      _ ≤ n*b := Nat.mul_le_mul_left _ (Nat.mul_div_le b (cutoff d r))
  have fixed := Nat.mul_le_mul_right b hn
  have padded := Nat.mul_le_mul_right r hb
  nlinarith only [coord, fixed, padded]

theorem height_budget {n b : ℕ} (G H : ℕ) (hn : 0 < n) (hb : 0 < b) :
    G*b + H*(b+1) ≤ (G+H*2)*(n*b) := by
  rw [add_mul, mul_assoc H]
  have le := Nat.le_mul_of_pos_left b hn
  exact Nat.add_le_add (Nat.mul_le_mul_left G le) (Nat.mul_le_mul_left H (by omega))

#print axioms cutoff_pos
#print axioms copy_budget
#print axioms height_budget
end ATG.Lift
