import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! Counting exponent lists without an entrywise bound on the high error.
A list of length b and total at most H*b has at most b units of quotient
mass after division by H+1. Store the remainders directly, and store the
quotients as the b separator positions in a binary word of length 2*b. -/

noncomputable section
namespace ATG.Lift
open Finset Filter

structure ExponentPlan (b H : ℕ) where
  val : Fin b → ℕ
  total : ∑ i, val i ≤ H*b

namespace ExponentPlan
variable {b H : ℕ}

private def quotients (e : ExponentPlan b H) (i : Fin b) := e.val i / (H+1)

private theorem mass (e : ExponentPlan b H) : ∑ i, e.quotients i ≤ b := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos H)
  rw [mul_sum]
  exact (sum_le_sum (fun i _ => Nat.mul_div_le (e.val i) (H+1))).trans
    (e.total.trans (Nat.mul_le_mul_right b (Nat.le_succ H)))

private def bar (e : ExponentPlan b H) (i : Fin b) : Fin (2*b) :=
  ⟨i.val + ∑ j ∈ Iic i, e.quotients j, by
    have hp := (sum_le_sum_of_subset (f := e.quotients) (subset_univ (Iic i))).trans e.mass
    omega⟩

private theorem increasing (e : ExponentPlan b H) : StrictMono e.bar := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij
    (sum_le_sum_of_subset (Iic_subset_Iic.mpr hij.le))

private def code (e : ExponentPlan b H) : Set (Fin (2*b)) × (Fin b → Fin (H+1)) :=
  (Set.range e.bar, fun i => ⟨e.val i % (H+1), Nat.mod_lt _ (Nat.succ_pos H)⟩)

private theorem injective : Function.Injective (code (b := b) (H := H)) := by
  intro e f eq
  have bars := (e.increasing.range_inj f.increasing).mp (congrArg Prod.fst eq)
  have quo : e.quotients = f.quotients := by
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have h := congrArg Fin.val (congrFun bars i)
      simp only [bar, Nat.add_right_inj] at h
      rw [Iic_eq_cons_Iio, sum_cons, sum_cons,
        sum_congr (s₂ := Iio i) rfl (fun j hj => ih j (mem_Iio.mp hj))] at h
      exact Nat.add_right_cancel h
  have same : e.val = f.val := by
    funext i
    have rem : e.val i % (H+1) = f.val i % (H+1) :=
      congrArg Fin.val (congrFun (congrArg Prod.snd eq) i)
    calc
      e.val i = e.val i % (H+1) + (H+1)*e.quotients i := (Nat.mod_add_div _ _).symm
      _ = f.val i % (H+1) + (H+1)*f.quotients i := by rw [rem,quo]
      _ = f.val i := Nat.mod_add_div _ _
  cases e
  cases f
  congr

instance : Fintype (ExponentPlan b H) := Fintype.ofInjective code injective
end ExponentPlan

theorem exponent_count (b H : ℕ) :
    Fintype.card (ExponentPlan b H) ≤ (4*(H+1))^b := by
  apply (Fintype.card_le_of_injective _ ExponentPlan.injective).trans
  rw [Fintype.card_prod,Fintype.card_set,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,pow_mul,mul_pow]
  exact le_rfl

theorem exponent_support {b M n lam : ℕ} (e : ExponentPlan b (M*n)) (hn : 0 < n)
    (h : ∀ i, e.val i ≠ 0 → lam*n ≤ e.val i) :
    lam * (univ.filter (fun i => e.val i ≠ 0)).card ≤ M*b := by
  let s := univ.filter (fun i => e.val i ≠ 0)
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ = ∑ _i ∈ s, lam*n := by rw [sum_const,smul_eq_mul]; unfold s; ring
    _ ≤ ∑ i ∈ s, e.val i := sum_le_sum fun i hi => h i (mem_filter.mp hi).2
    _ ≤ ∑ i, e.val i := sum_le_sum_of_subset (subset_univ _)
    _ ≤ M*n*b := e.total
    _ = _ := by ring

theorem exponent_budget (M r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, ((4*(M*n+1))^b)^r ≤ 2^(n*b) := by
  have lim := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) r
    (by norm_num : (1:ℝ) < 2)).const_mul_left (↑((4*(M+1))^r : ℕ))
  filter_upwards [lim.bound (by norm_num : (0:ℝ) < 1), eventually_ge_atTop 1] with n h hn
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  have hn' : (4*(M+1))^r*n^r ≤ 2^n := by exact_mod_cast h
  have hbase : 4*(M*n+1) ≤ 4*(M+1)*n := by rw [mul_assoc 4 (M+1), add_mul]; omega
  intro b
  rw [← pow_mul, mul_comm b, pow_mul, pow_mul 2]
  apply Nat.pow_le_pow_left
  apply (Nat.pow_le_pow_left hbase r).trans
  rwa [mul_pow]

theorem exponent_rate (M r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, Fintype.card (ExponentPlan b (M*n)) ^ r ≤ 2^(n*b) := by
  filter_upwards [exponent_budget M r] with n h
  exact fun b => (Nat.pow_le_pow_left (exponent_count b (M*n)) r).trans (h b)

#print axioms exponent_count
#print axioms exponent_support
#print axioms exponent_budget
#print axioms exponent_rate
end ATG.Lift
