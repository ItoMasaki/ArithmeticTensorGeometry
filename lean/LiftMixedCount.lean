import LiftCount

/-! Budgets for two successive truncated expansions. Both coordinate
expansions use the same fraction of positions. Each pays for at most
one eighth of the copy exponent. -/
namespace ATG.Lift

def mixCutoff (d r : ℕ) := 8*(d+1)*r

theorem mixCutoff_pos (d : ℕ) {r : ℕ} (hr : 0 < r) : 0 < mixCutoff d r := by
  unfold mixCutoff
  positivity

theorem mix_budget {n b r L w : ℕ} (d : ℕ) (hr : 0 < r) (hn : 8*r ≤ n)
    (hb : L+w ≤ b) :
    (2^(b + (d*n*(b / mixCutoff d r) + (b + (d*n*(b / mixCutoff d r) + (L+b))))) *
      2^w)^r ≤ 2^(n*b) := by
  rw [← pow_add, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have coord : 8 * (d*n*(b / mixCutoff d r)) * r ≤ n*b := by
    calc
      _ = n * (8*d*r * (b / mixCutoff d r)) := by ring
      _ ≤ n * (mixCutoff d r * (b / mixCutoff d r)) := by
        have room : 8*d*r < mixCutoff d r :=
          Nat.mul_lt_mul_of_pos_right (show 8*d < 8*(d+1) by omega) hr
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ room.le)
      _ ≤ n*b := Nat.mul_le_mul_left _ (Nat.mul_div_le b (mixCutoff d r))
  have fixed := Nat.mul_le_mul_right b hn
  have padded := Nat.mul_le_mul_right r hb
  nlinarith only [coord, fixed, padded, Nat.zero_le (n*b)]

theorem mix_rates {n b c D G : ℕ} (hD : 0 < D) :
    c*(n*b) ≤ (c*D*n)*(b/D+1) ∧
    c*(n*b)+(G+2)*b ≤ ((c*n+G+2)*D)*(b/D+1) := by
  have enough : b ≤ D*(b/D+1) := by
    rw [mul_add, mul_one, mul_comm D]
    exact (Nat.lt_div_mul_add (a := b) hD).le
  constructor
  · calc
      _ = (c*n)*b := by ring
      _ ≤ (c*n)*(D*(b/D+1)) := Nat.mul_le_mul_left _ enough
      _ = _ := by ring
  · calc
      _ = (c*n+G+2)*b := by ring
      _ ≤ (c*n+G+2)*(D*(b/D+1)) := Nat.mul_le_mul_left _ enough
      _ = _ := by ring

#print axioms mixCutoff_pos
#print axioms mix_budget
#print axioms mix_rates
end ATG.Lift
