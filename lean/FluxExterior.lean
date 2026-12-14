import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Integer exterior operators on the subset basis used in the endpoint split. -/
namespace ATG.Flux.Exterior
open Finset
variable {ι : Type} [LinearOrder ι]

/-- Position sign of a new basis vector in increasing order. -/
def sign (i : ι) (s : Finset ι) : ℤ := (-1 : ℤ) ^ (s.filter (· < i)).card

/-- Coefficient at s after left exterior multiplication by the i-th basis vector. -/
def wedge (i : ι) (f : Finset ι → ℤ) (s : Finset ι) : ℤ :=
  if i ∈ s then sign i s * f (s.erase i) else 0

/-- Coefficient at s after contraction against the j-th dual basis vector. -/
def contract (j : ι) (f : Finset ι → ℤ) (s : Finset ι) : ℤ :=
  if j ∈ s then 0 else sign j s * f (insert j s)

theorem sign_insert {i j : ι} {s : Finset ι} (hj : j ∉ s) :
    sign i (insert j s) = if j < i then -sign i s else sign i s := by
  unfold sign
  rw [filter_insert]
  split
  · rw [card_insert_of_not_mem (by simp [hj]), pow_succ]
    ring
  · rfl

theorem sign_erase {i j : ι} {s : Finset ι} (hj : j ∈ s) :
    sign i (s.erase j) = if j < i then -sign i s else sign i s := by
  have h := sign_insert (i := i) (not_mem_erase j s)
  rw [insert_erase hj] at h
  split at h <;> simp [h, *]

theorem sign_sq (i : ι) (s : Finset ι) : sign i s ^ 2 = 1 := by
  unfold sign
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- Integer matrix anticommutator. Each path uses one adjacent degree,
and their sum on every input contracts to the Kronecker identity. -/
theorem anticommutator (i j : ι) (f : Finset ι → ℤ) :
    (contract j (wedge i f) + wedge i (contract j f)) = if i = j then f else 0 := by
  funext s
  rw [Pi.add_apply]
  by_cases hij : i = j
  · subst j
    have h : sign i s * (sign i s * f s) = f s := by
      rw [← mul_assoc, ← sq, sign_sq, one_mul]
    by_cases hi : i ∈ s
    · simp [contract, wedge, hi, sign_erase hi, h]
    · simp [contract, wedge, hi, sign_insert hi, h]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [contract, wedge, hi, hj, hij, Ne.symm hij]
    · rcases lt_or_gt_of_ne hij with h|h <;>
        simp [contract, wedge, hi, hj, hij, Ne.symm hij, h, not_lt.mpr (le_of_lt h),
          erase_insert_of_ne (Ne.symm hij), sign_insert hj, sign_erase hi] <;> ring
  · simp [contract, wedge, hi, hij]

#print axioms anticommutator

/-- Choose the degree by rounding p/(1+u) up, where u is 2^c.
The two intermediate dimensions have ratios at most u and 2/u. -/
theorem positive_split {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ p) :
    ∃ d : ℕ, 0 < d ∧ d < p ∧
      (p.choose (d+1) : ℝ) ≤ u * p.choose d ∧
      u * p.choose (d-1) ≤ 2 * (p.choose d : ℝ) := by
  have hr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hu0 : 0 < u := by linarith
  let d := ⌈(p:ℝ)/(1+u)⌉₊
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have hdp : d ≤ p-1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, div_le_iff₀ (by positivity)]
    nlinarith
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hdp' : (d:ℝ) < p := by exact_mod_cast (by omega : d < p)
  have hupp : (p:ℝ) - d ≤ u*((d:ℝ)+1) := by
    have h := (div_le_iff₀ (by positivity : 0 < 1+u)).mp (Nat.le_ceil (p/(1+u) : ℝ))
    change (p:ℝ) ≤ d*(1+u) at h
    linarith
  have hlow : u*d ≤ 2*((p:ℝ)-d+1) := by
    by_cases h : d = 1
    · rw [h, Nat.cast_one]
      linarith
    have h₂ : (2:ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have hround : (d:ℝ) < p/(1+u)+1 := Nat.ceil_lt_add_one (by positivity)
    have hdiv := (lt_div_iff₀ (by positivity : 0 < 1+u)).mp (sub_lt_iff_lt_add.mpr hround)
    nlinarith
  refine ⟨d, hd, by omega, ?_, ?_⟩
  · have eq := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq p d)
    push_cast [Nat.cast_sub (by omega : d ≤ p)] at eq
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (d:ℝ)+1)
    rw [eq, mul_comm u, mul_assoc]
    exact mul_le_mul_of_nonneg_left hupp (by positivity)
  · have eqN := Nat.choose_succ_right_eq p (d-1)
    rw [Nat.sub_add_cancel hd] at eqN
    have eq := congrArg (Nat.cast : ℕ → ℝ) eqN
    push_cast [Nat.cast_sub (by omega : d-1 ≤ p), Nat.cast_sub hd] at eq
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < p-d+1 by linarith)
    linarith only [congrArg (u * ·) eq, mul_le_mul_of_nonneg_left hlow
      (Nat.cast_nonneg (α := ℝ) (p.choose d))]

#print axioms positive_split

/-- The common factor of two covers both signs of c. The complementary
degree exchanges the two neighbors when u < 1. -/
theorem split {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : 0 < u)
    (lo : u⁻¹ ≤ p) (hi : u ≤ p) :
    ∃ d : ℕ, 0 < d ∧ d < p ∧
      (p.choose (d+1) : ℝ) ≤ 2*u * p.choose d ∧
      u * p.choose (d-1) ≤ 2 * (p.choose d : ℝ) := by
  rcases le_total 1 u with h|h
  · obtain ⟨d, hd, hd', ha, hb⟩ := positive_split hp h hi
    exact ⟨d, hd, hd', ha.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), hb⟩
  · obtain ⟨k, hk, hk', ha, hb⟩ := positive_split hp ((one_le_inv₀ hu).mpr h) lo
    refine ⟨p-k, by omega, by omega, ?_, ?_⟩
    · rw [Nat.choose_symm hk'.le, show p-k+1 = p-(k-1) by omega,
        Nat.choose_symm (by omega : k-1 ≤ p)]
      rw [inv_mul_le_iff₀ hu] at hb
      simpa only [mul_left_comm u, mul_assoc] using hb
    · rw [Nat.choose_symm hk'.le, show p-k-1 = p-(k+1) by omega, Nat.choose_symm hk']
      rw [le_inv_mul_iff₀ hu] at ha
      exact ha.trans (by linarith [Nat.cast_nonneg (α := ℝ) (p.choose k)])

#print axioms split

open Real

/-- At c = log₂(u), each direction costs at most one extra bit. -/
theorem split_bits {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : 0 < u)
    (lo : u⁻¹ ≤ p) (hi : u ≤ p) :
    ∃ d : ℕ, 0 < d ∧ d < p ∧
      log ((p.choose (d+1) : ℝ) / p.choose d) / log 2 ≤ log u / log 2 + 1 ∧
      log ((p.choose (d-1) : ℝ) / p.choose d) / log 2 ≤ -(log u / log 2) + 1 := by
  obtain ⟨d, hd, hd', h₁, h₂⟩ := split hp hu lo hi
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hc (k : ℕ) (h : k ≤ p) : (0:ℝ) < p.choose k := by exact_mod_cast Nat.choose_pos h
  have hdc := hc d hd'.le
  refine ⟨d, hd, hd', ?_, ?_⟩
  · have e := log_le_log (div_pos (hc (d+1) hd') hdc) ((div_le_iff₀ hdc).mpr h₁)
    rw [log_mul (by norm_num) hu.ne'] at e
    rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
    linarith
  · have hratio : (p.choose (d-1) : ℝ) / p.choose d ≤ 2 / u := by
      rw [div_le_div_iff₀ hdc hu, mul_comm]
      exact h₂
    have e := log_le_log (div_pos (hc (d-1) (by omega)) hdc) hratio
    rw [log_div (by norm_num) hu.ne'] at e
    rw [div_le_iff₀ h2, add_mul, neg_mul, div_mul_cancel₀ _ h2.ne']
    linarith

#print axioms split_bits
end ATG.Flux.Exterior
