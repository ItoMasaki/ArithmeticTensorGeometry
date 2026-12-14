import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Integer arithmetic of the divisible-error diagonal lift. The reciprocal
cutoff is 1/j. All rational inequalities are cleared of denominators. -/

namespace ATG.Precision.Branch
open Finset

def ceilDiv (a d : ℕ) := (a + d - 1) / d

def generations (n h j : ℕ) := 4 + ceilDiv (4 * h) n + 4 * j

variable {n b h j R r M d count : ℕ}

theorem cover (b : ℕ) (hR : 0 < R) : b ≤ ceilDiv b R * R := by
  unfold ceilDiv
  have := Nat.lt_div_mul_add (a := b + R - 1) hR
  omega

theorem below (hb : 0 < b) (hR : 0 < R) (hr : r = ceilDiv b R) :
    (r - 1) * R < b := by
  have hp : 0 < r := by
    by_contra! hz
    have := cover b hR
    rw [← hr, show r = 0 by omega, zero_mul] at this
    omega
  have bound : r * R ≤ b + R - 1 := hr ▸ Nat.div_mul_le_self _ _
  rw [Nat.sub_mul, one_mul]
  omega

/-- Choose R with R ≥ 4 + 4h/n + 4j, and bound this choice linearly in h. -/
theorem budget (hn : 0 < n) (h j : ℕ) :
    4*h + (4 + 4*j)*n ≤ generations n h j * n ∧
    generations n h j ≤ (4 + 4*j) * (2 + h) := by
  unfold generations
  constructor
  · nlinarith only [cover (4*h) hn]
  · have bound : ceilDiv (4*h) n ≤ 4*h := by
      unfold ceilDiv
      apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul hn]
      have := Nat.mul_le_mul_left (4*h) hn
      rw [Nat.succ_mul (4*h) n]
      omega
    nlinarith only [bound, Nat.zero_le (j*h), Nat.zero_le j]

/-- A branch with fewer than r low factors spends at most a quarter
of the available exponent on their common denominator. -/
theorem quarter (hn : 0 < n) (hb : 0 < b)
    (hR : 4*h + (4 + 4*j)*n ≤ R*n) (hr : r = ceilDiv b R) :
    h * (r - 1) ≤ n*b / 4 ∧ 4*j * (r - 1) ≤ b := by
  have h₁ : 4*h ≤ R*n := by omega
  have h₂ : 4 + 4*j ≤ R := Nat.le_of_mul_le_mul_right (by omega) hn
  have cut := below hb (show 0 < R by omega) hr
  constructor
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    calc
      _ = (4*h) * (r-1) := by ring
      _ ≤ R*n * (r-1) := Nat.mul_le_mul_right _ h₁
      _ = n * ((r-1) * R) := by ring
      _ ≤ n*b := Nat.mul_le_mul_left _ cut.le
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show 4*j ≤ R by omega)).trans cut.le

theorem retained_exponent (hn : 0 < n) (hb : 0 < b)
    (hR : 4*h + (4 + 4*j)*n ≤ R*n) (hr : r = ceilDiv b R)
    (few : count < r) (high : (M+2)*n*b ≤ d) :
    M*n*b + h*count ≤ d ∧ M*n*b ≤ d - h*count := by
  have cost := (Nat.mul_le_mul_left h (show count ≤ r-1 by omega)).trans
    (quarter hn hb hR hr).1
  have small := cost.trans (Nat.div_le_self _ _)
  have keep : M*n*b + h*count ≤ d := by nlinarith only [high, small, Nat.zero_le (n*b)]
  exact ⟨keep, Nat.le_sub_of_add_le keep⟩

/-- Along any one path the processed positions are fresh. Counting their
disjoint union bounds the number of completed generations by R. -/
theorem depth_bound {g : ℕ} (hb : 0 < b) (hR : 0 < R) (hr : r = ceilDiv b R)
    (processed : Fin g → Finset (Fin b))
    (fresh : Set.PairwiseDisjoint Set.univ processed)
    (many : ∀ i, r ≤ (processed i).card) : g ≤ R := by
  have covers : b ≤ r * R := by rw [hr]; exact cover b hR
  have pos : 0 < r := by
    by_contra! hz
    rw [show r = 0 by omega, zero_mul] at covers
    omega
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    g*r = ∑ _i : Fin g, r := by simp
    _ ≤ ∑ i, (processed i).card := sum_le_sum fun i _ => many i
    _ = (univ.biUnion processed).card := by
      rw [card_biUnion (by simpa using fresh)]
    _ ≤ b := by simpa using card_le_univ (univ.biUnion processed)
    _ ≤ R*r := by rwa [mul_comm]

#print axioms budget
#print axioms quarter
#print axioms retained_exponent
#print axioms depth_bound
end ATG.Precision.Branch
