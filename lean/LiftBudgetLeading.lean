import LiftRadixBuild

/-! Positive digits cannot cancel. A nonzero digit at exponent e
forces the magnitude of the original matrix entry to be at least D^e. -/
noncomputable section
namespace ATG.Shared.Leading
open ATG.Radix Finset
variable {D : ℕ}
theorem unsigned (hd : 2 ≤ D) (m : ℕ) (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) :
    ∃ a : Fin m → ℤ, (∀ i, |a i| ≤ D) ∧
      (∀ i, 0 ≤ a i) ∧ 0 ≤ value D a ∧ value D a ≤ x ∧ x - value D a ≤ ((D : ℝ)^m)⁻¹ := by
  have hp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  induction m generalizing x with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [value], by simpa [value] using lo,
      by simpa [value] using hi⟩
  | succ m ih =>
    let z := ⌊(D : ℝ)*x⌋
    have hz : 0 ≤ z := Int.floor_nonneg.mpr (by positivity)
    have hu : z ≤ D := by
      have ht : (z : ℝ) ≤ (D : ℝ) := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast ht
    obtain ⟨a,ha,nn,h₀,h₁,h₂⟩ := ih (D*x-z) (sub_nonneg.mpr (Int.floor_le _))
      (by have := Int.lt_floor_add_one ((D : ℝ)*x); unfold z; linarith)
    refine ⟨Fin.cons z a, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [abs_of_nonneg hz] using hu
      | succ j => simpa using ha j
    have pos (i : Fin (m+1)) : (0:ℤ) ≤ (Fin.cons z a : Fin (m+1) → ℤ) i := by
      cases i using Fin.cases with
      | zero => simpa using hz
      | succ j => simpa using nn j
    refine ⟨pos,?_⟩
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
      (∀ i, a i ≠ 0 → (D : ℝ)^(H : ℤ) / (D : ℝ)^(i.val+1) ≤ |x|) ∧
      |(D : ℝ)^H * value D a| ≤ |x| ∧
      |x - (D : ℝ)^H * value D a| ≤ (D : ℝ)^H / (D : ℝ)^m := by
  have hp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hs : (0 : ℝ) < (D : ℝ)^H := by positivity
  obtain ⟨a,ha,nn,h₀,h₁,h₂⟩ := unsigned hd m (|x| / (D : ℝ)^H)
    (by positivity) (div_le_one_of_le₀ hx hs.le)
  have hle := (le_div_iff₀ hs).mp h₁
  have err := (div_le_iff₀ hs).mp (sub_le_iff_le_add.mp h₂)
  rw [div_eq_mul_inv]
  have lower (i : Fin m) (hi : a i ≠ 0) :
      (D : ℝ)^(H : ℤ) / (D : ℝ)^(i.val+1) ≤ |x| := by
    have one : (1:ℝ) ≤ a i := by exact_mod_cast (show (1:ℤ) ≤ a i by have := nn i; omega)
    have term : 1 / (D : ℝ)^(i.val+1) ≤ value D a := by
      unfold value
      refine (div_le_div_of_nonneg_right one (by positivity)).trans ?_
      exact single_le_sum (f := fun j => (a j : ℝ) / (D : ℝ)^(j.val+1))
        (fun j _ => div_nonneg (Int.cast_nonneg.mpr (nn j)) (by positivity)) (mem_univ i)
    rw [zpow_natCast,div_eq_inv_mul]
    rw [one_div] at term
    exact (mul_le_mul_of_nonneg_right term hs.le).trans hle
  by_cases h : 0 ≤ x
  · refine ⟨a,ha,lower,?_⟩
    rw [abs_of_nonneg h] at hle err ⊢
    refine ⟨by rw [abs_of_nonneg (by positivity)]; linarith, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have neg : value D (fun i => -a i) = -value D a := by simp [value,neg_div]
    refine ⟨fun i => -a i,fun i => by simpa using ha i,fun i hi => lower i (by simpa using hi),?_⟩
    rw [abs_of_neg (lt_of_not_ge h)] at hle err ⊢
    rw [neg,mul_neg,abs_neg,abs_of_nonneg (by positivity),abs_of_nonpos (by linarith)]
    constructor <;> linarith


#print axioms signed
end ATG.Shared.Leading
