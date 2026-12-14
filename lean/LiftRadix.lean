import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Signed radix planes. Precision m does not affect the upper exponent H.
The endpoint digit D allows exact representation of both closed endpoints. -/
noncomputable section
namespace ATG.Radix
open Finset

variable {D : ℕ}

def value (D : ℕ) {m : ℕ} (a : Fin m → ℤ) : ℝ :=
  ∑ i, (a i : ℝ) / (D : ℝ)^(i.val+1)

theorem unsigned (hd : 2 ≤ D) (m : ℕ) (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) :
    ∃ a : Fin m → ℤ, (∀ i, |a i| ≤ D) ∧
      0 ≤ value D a ∧ value D a ≤ x ∧ x - value D a ≤ ((D : ℝ)^m)⁻¹ := by
  have hp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  induction m generalizing x with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [value], by simpa [value] using lo,
      by simpa [value] using hi⟩
  | succ m ih =>
    let z := ⌊(D : ℝ)*x⌋
    have hz : 0 ≤ z := Int.floor_nonneg.mpr (by positivity)
    have hu : z ≤ D := by
      have ht : (z : ℝ) ≤ (D : ℝ) := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast ht
    obtain ⟨a,ha,h₀,h₁,h₂⟩ := ih (D*x-z) (sub_nonneg.mpr (Int.floor_le _))
      (by have := Int.lt_floor_add_one ((D : ℝ)*x); unfold z; linarith)
    refine ⟨Fin.cons z a, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [abs_of_nonneg hz] using hu
      | succ j => simpa using ha j
    have eq : value D (Fin.cons z a) = (z + value D a) / D := by
      unfold value
      rw [Fin.sum_univ_succ, add_div, div_eq_mul_inv (∑ i, (a i : ℝ) / (D : ℝ)^(i.val+1)), sum_mul]
      simp only [Fin.cons_zero, Fin.val_zero, zero_add, pow_one, Fin.cons_succ,
        Fin.val_succ, ← div_eq_mul_inv, div_div]
      congr 1
    rw [eq, pow_succ, mul_inv, ← div_eq_mul_inv]
    refine ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    linarith

theorem signed (hd : 2 ≤ D) (H m : ℕ) (x : ℝ) (hx : |x| ≤ (D : ℝ)^H) :
    ∃ a : Fin m → ℤ, (∀ i, |a i| ≤ D) ∧
      |(D : ℝ)^H * value D a| ≤ |x| ∧
      |x - (D : ℝ)^H * value D a| ≤ (D : ℝ)^H / (D : ℝ)^m := by
  have hp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hs : (0 : ℝ) < (D : ℝ)^H := by positivity
  obtain ⟨a,ha,h₀,h₁,h₂⟩ := unsigned hd m (|x| / (D : ℝ)^H)
    (by positivity) (div_le_one_of_le₀ hx hs.le)
  have hle := (le_div_iff₀ hs).mp h₁
  have err := (div_le_iff₀ hs).mp (sub_le_iff_le_add.mp h₂)
  rw [div_eq_mul_inv]
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hle err ⊢
    refine ⟨a,ha,by rw [abs_of_nonneg (by positivity)]; linarith, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have neg : value D (fun i => -a i) = -value D a := by simp [value,neg_div]
    rw [abs_of_neg (lt_of_not_ge h)] at hle err ⊢
    refine ⟨fun i => -a i,fun i => by simpa using ha i,?_⟩
    rw [neg,mul_neg,abs_neg,abs_of_nonneg (by positivity),abs_of_nonpos (by linarith)]
    constructor <;> linarith

variable {ι : Type}

theorem product_error (s : Finset ι) (x y : ι → ℝ) {B ε : ℝ} (hb : 0 ≤ B)
    (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ B) (he : ∀ i, |x i - y i| ≤ B * ε) :
    |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| ≤ s.card * B^s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have bound : |∏ i ∈ s, y i| ≤ B^s.card := by
      rw [abs_prod, ← prod_const]
      exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hy i
    rw [prod_insert ha,prod_insert ha,card_insert_of_not_mem ha,
        show x a * (∏ i ∈ s, x i) - y a * (∏ i ∈ s, y i) =
          x a * ((∏ i ∈ s, x i) - ∏ i ∈ s, y i) + (x a - y a) * ∏ i ∈ s, y i by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,pow_succ,Nat.cast_add,Nat.cast_one]
    exact (add_le_add (mul_le_mul (hx a) ih (abs_nonneg _) hb)
      (mul_le_mul (he a) bound (abs_nonneg _) ((abs_nonneg _).trans (he a)))).trans
      (le_of_eq (by ring))

#print axioms signed
#print axioms product_error
end ATG.Radix
