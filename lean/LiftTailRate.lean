import LiftBudgetSlots
import PrecisionBranch

/-! Bound the number of nodes in terms of a depth budget. At fixed
block size and depth the polynomial factor costs one radix digit per
repetition eventually. The noise rate can be chosen before the depth. -/
namespace ATG.Shared.Budgeted
open ATG.Precision Filter

theorem nodes_rate {D g G : ℕ} (hd : 2 ≤ D) (hg : 2+2*g ≤ D^G) (n F : ℕ) :
    ∀ᶠ b : ℕ in atTop,
      (2+2*(g:ℝ))^b * (1+(((F*b)^n : ℕ) : ℝ))^(g+1) ≤ (D : ℝ)^((G+1)*b) := by
  filter_upwards [polynomial g n F] with b poly
  have h : (2+2*g)^b * (1+(F*b)^n)^(g+1) ≤ D^((G+1)*b) := by
    rw [pow_mul D,pow_succ D G,mul_pow (D^G) D]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hg b) (poly.trans (Nat.pow_le_pow_left hd b))
  exact_mod_cast h

theorem generations_rate {D k n h j : ℕ} (hd : 2 ≤ D) (hn : 10+8*j ≤ n)
    (hh : 2+h ≤ D^(k*n)) :
    2+2*Branch.generations n h j ≤ D^((k+1)*n) := by
  have hg := (Branch.budget (n := n) (by omega) h j).2
  have hn' := hn.trans ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left hd n))
  calc
    _ ≤ (10+8*j)*(2+h) := by nlinarith only [hg,Nat.zero_le h]
    _ ≤ D^n * D^(k*n) := Nat.mul_le_mul hn' hh
    _ = _ := by rw [← pow_add,add_mul,one_mul,add_comm n]

theorem cutoff_rate {p C Q n b : ℕ} (hp : 0 < p) (hq : C*p ≤ Q) :
    C*n*b ≤ Q*n*(b/p+1) := by
  have he : b < p*(b/p+1) :=
    (Nat.div_lt_iff_lt_mul hp).mp (by omega) |>.trans_eq (mul_comm _ _)
  calc
    _ ≤ C*n*(p*(b/p+1)) := Nat.mul_le_mul_left _ he.le
    _ = C*p*n*(b/p+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n hq)

#print axioms nodes_rate
#print axioms generations_rate
#print axioms cutoff_rate
end ATG.Shared.Budgeted
