import LiftTailPower
import PrecisionNoise

/-! A lattice noise certificate for an integral target forces both the
low term and the approximation to be real, even for complex inputs. -/
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Precision

theorem real_noise {ι K : Type} [RCLike K] {A : ι → Type} {D h q : ℕ}
    (hd : 2 ≤ D) (Y : Tensor A) (integral : ∀ z, ∃ y : ℤ, Y z = y)
    (U : Key A → K) (noise : ∀ u, Noise true D h q (Y u) (U u)) :
    ∃ (X N : Key A → ℝ) (Z T : Key A → ℤ), (fun x => (X x : K)) = U ∧
      (∀ x, (Z x : ℝ) = X x + N x) ∧ (∀ x, ∃ z : ℤ, (D : ℝ)^h * X x = z) ∧
      (∀ x, |N x| ≤ ((D : ℝ)^q)⁻¹) ∧ ∀ x, (Z x : ℝ) + (D : ℝ)^q * T x = (Y x : ℝ) := by
  choose y hy using integral
  simp only [Noise,↓reduceIte] at noise
  choose T l eq small clear using noise
  choose w hw using clear
  let Z := fun x => y x - (D : ℤ)^q * T x
  let N := fun x => (w x : ℝ) / (D : ℝ)^h
  have low (x) : (N x : K) = l x := by
    unfold N
    rw [RCLike.ofReal_div,RCLike.ofReal_pow,RCLike.ofReal_natCast,
      RCLike.ofReal_intCast,div_eq_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))]
    rw [mul_comm,hw]
  refine ⟨fun x => Z x - N x,N,Z,T,?_,fun _ => by simp,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · funext x
    rw [RCLike.ofReal_sub,low,RCLike.ofReal_intCast]
    unfold Z
    have ex := eq x
    rw [hy x,Rat.cast_intCast] at ex
    push_cast
    rw [ex]
    ring
  · refine ⟨(D : ℤ)^h * Z x - w x,?_⟩
    push_cast
    unfold N
    rw [mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))]
  · simpa only [← low x,RCLike.norm_ofReal,Real.norm_eq_abs] using small x
  · simp [Z,hy]

#print axioms real_noise
end ATG.Shared.Budgeted
