import ModOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The reciprocal integer copy rates in `Rel` capture exactly the quantifier
over arbitrary positive real rates in the definition of modular comparison. -/

noncomputable section
namespace ATG.ModOrder
open Filter

/-- Take the positive integer power on both sides. This includes zero copies
and the zeroth tensor power, without taking a logarithm of the copy count. -/
theorem copy_bound_iff (m n r : ℕ) (hr : 0 < r) :
    m ^ r ≤ 2 ^ n ↔ (m : ℝ) ≤ (2 : ℝ) ^ (1 / (r : ℝ) * n) := by
  have h : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg m)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hr.ne',
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_right_comm,
    one_div_mul_cancel h, one_mul, Real.rpow_natCast]
  exact_mod_cast Iff.rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (B i)] (X : Tensor A) (Y : Tensor B)

/-- The same tensors, maps and error bounds with a real exponent on the copy budget. -/
def RealTest (ε : ℝ) (c K n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : Maps (Axis A n) (Axis B n) J),
    (Fintype.card J : ℝ) ≤ (2 : ℝ) ^ (ε * n) ∧ Bounded (K*n) f ∧
    Accuracy (c*n) (power X n) (run f (power Y n))

def RealRel : Prop :=
  Dyadic X ∧ Dyadic Y ∧ ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c →
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, RealTest X Y ε c K n

theorem test_iff_real {r c K n : ℕ} (hr : 0 < r) :
    Test X Y r c K n ↔ RealTest X Y (1 / (r : ℝ)) c K n := by
  simp only [Test, RealTest, copy_bound_iff _ _ _ hr]

/-- One reciprocal rate below ε supplies a single K and a single tail
working for that ε and c. The maps on this tail are unchanged. -/
theorem rel_iff_real : Rel X Y ↔ RealRel X Y := by
  constructor
  · rintro ⟨dx, dy, h⟩
    refine ⟨dx, dy, ?_⟩
    intro ε hε c hc
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := h (r+1) (Nat.succ_pos _) c hc
    refine ⟨K, ?_⟩
    filter_upwards [hK] with n hn
    obtain ⟨J, inst, f, copies, rest⟩ := (test_iff_real X Y (Nat.succ_pos r)).mp hn
    refine ⟨J, inst, f, copies.trans ?_, rest⟩
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (by simpa using hr.le) (Nat.cast_nonneg n)
  · rintro ⟨dx, dy, h⟩
    refine ⟨dx, dy, ?_⟩
    intro r hr c hc
    obtain ⟨K, hK⟩ := h (1 / (r : ℝ)) (by positivity) c hc
    exact ⟨K, hK.mono fun _ hn => (test_iff_real X Y hr).mpr hn⟩

#print axioms copy_bound_iff
#print axioms test_iff_real
#print axioms rel_iff_real
end ATG.ModOrder
