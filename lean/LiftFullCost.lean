import LiftFullOrder
import Mathlib.Data.Nat.Log

/-! The least integer number of full-set selector bits. The source
size may lie strictly between consecutive powers of two. -/
namespace ATG.Lift.Full
open ATG.Precision Finset

variable {ι I : Type} [Fintype I]

/-- Compute the deficit in whole bits by taking a floor on the
available alphabet before subtraction. Natural subtraction clips at 0. -/
def minSelector (t x : I → ℕ) : ℕ :=
  (∑ i, t i) - Nat.log 2 (∑ i, 2^(x i))

theorem capacity [Nonempty I] {t x : I → ℕ} {k : ℕ} :
    (∏ i, 2^(t i)) ≤ (2:ℕ)^k * (∑ i, 2^(x i)) ↔ minSelector t x ≤ k := by
  let R := ∑ i, (2:ℕ)^(x i)
  let T := ∑ i, t i
  have hR : R ≠ 0 := (sum_pos (fun _ _ => by positivity) univ_nonempty).ne'
  rw [prod_pow_eq_pow_sum]
  change 2^T ≤ 2^k * R ↔ T - Nat.log 2 R ≤ k
  constructor
  · intro h
    by_cases less : k ≤ T
    · have le : 2^(T-k) ≤ R := by
        apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^k)
        rwa [← pow_add, Nat.add_sub_of_le less]
      have := Nat.le_log_of_pow_le (by decide : 1 < 2) le
      omega
    · omega
  · intro h
    calc
      _ ≤ 2^(k + Nat.log 2 R) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hR)

/-- The minimum applies to modular comparison itself, even with
bounded-height local maps, two simultaneous errors and external copies. -/
theorem selector_iff [DecidableEq I] [Nonempty I] [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {t x : I → ℕ} {k : ℕ} :
    target (sites ι I) t ≤ supply (sites ι I) x k ↔ minSelector t x ≤ k :=
  le_iff.trans capacity

#print axioms capacity
#print axioms selector_iff

/-- Two labels of sizes 2 and 4 demand eight letters. Their direct
sum has six letters and needs one selector bit. -/
example : minSelector (fun i : Bool => if i then 1 else 2)
    (fun i : Bool => if i then 1 else 2) = 1 := by
  apply Nat.le_antisymm
  · rw [← capacity]
    norm_num [Fintype.sum_bool, Fintype.prod_bool]
  · have lower : ¬ minSelector (fun i : Bool => if i then 1 else 2)
        (fun i : Bool => if i then 1 else 2) ≤ 0 := by
      rw [← capacity]
      norm_num [Fintype.sum_bool, Fintype.prod_bool]
    omega

example : minSelector (fun i : Bool => if i then 1 else 2)
    (fun _ : Bool => 2) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← capacity]
  norm_num [Fintype.sum_bool, Fintype.prod_bool]
end ATG.Lift.Full
