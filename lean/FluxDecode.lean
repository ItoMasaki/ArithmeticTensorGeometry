import Chambers
import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Signed boundary decoding on the entire ambient space. Each row sums over
the erased legs, with the sign of a single decoded support word. The
coefficient of an invalid reading vanishes even off the ideal support. -/
noncomputable section
namespace ATG.Boundary
open Finset
open scoped Classical

/-- X is the ambient set of boundary words. S selects the support. The
distinguished pole cancels the coefficient sign. -/
structure Decoder (V X : Type) (S : X → Prop) where
  pole : V
  read : V → X → Option (Subtype S)
  correct : ∀ v (x : Subtype S), read v x.val = some x
  B : X → ℤ
  off : ∀ x, ¬ S x → B x = 0
  unit : ∀ x, S x → B x = 1 ∨ B x = -1

namespace Decoder
variable {V X : Type} {S : X → Prop} (D : Decoder V X S)

/-- If the incoming projection is bijective on the support, invert it
on each pole separately. An ambient word need not decode consistently. -/
def ofEquiv (pole : V) {Y : V → Type} (proj : ∀ v, X → Y v)
    (e : ∀ v, Subtype S ≃ Y v) (h : ∀ v x, proj v x.val = e v x)
    (B : X → ℤ) (off : ∀ x, ¬ S x → B x = 0)
    (unit : ∀ x, S x → B x = 1 ∨ B x = -1) : Decoder V X S where
  pole := pole
  read v x := some ((e v).symm (proj v x))
  correct v x := by rw [h, Equiv.symm_apply_apply]
  B := B
  off := off
  unit := unit

def weight (y : V → Subtype S) (x : X) : ℤ :=
  if ∀ v, D.read v x = some (y v) then D.B (y D.pole).val else 0

def diagonal (y : V → Subtype S) : ℤ :=
  if ∀ v, y v = y D.pole then 1 else 0

theorem weight_le (y : V → Subtype S) (x : X) : |(D.weight y x : ℝ)| ≤ 1 := by
  unfold weight
  split
  · rcases D.unit _ (y D.pole).property with h|h <;> simp [h]
  · simp

variable [Fintype X]

def decodeInt : (X → ℤ) →ₗ[ℤ] ((V → Subtype S) → ℤ) where
  toFun f y := ∑ x, D.weight y x * f x
  map_add' f g := by ext y; simp [mul_add, sum_add_distrib]
  map_smul' a f := by ext y; simp [mul_sum, mul_left_comm]

def decode : (X → ℝ) →ₗ[ℝ] ((V → Subtype S) → ℝ) where
  toFun f y := ∑ x, (D.weight y x : ℝ) * f x
  map_add' f g := by ext y; simp [mul_add, sum_add_distrib]
  map_smul' a f := by ext y; simp [mul_sum, mul_left_comm]

theorem decode_ideal : D.decodeInt D.B = D.diagonal := by
  funext y
  change (∑ x, D.weight y x * D.B x) = _
  rw [sum_eq_single (y D.pole).val]
  · unfold weight diagonal
    simp only [D.correct, Option.some.injEq]
    split
    · next h =>
      rw [if_pos (fun v => (h v).symm)]
      rcases D.unit _ (y D.pole).property with hu|hu <;> simp [hu]
    · next h =>
      rw [if_neg (fun h' => h fun v => (h' v).symm), zero_mul]
  · intro x _ h
    by_cases hx : S x
    · have hz : ¬ ∀ v, D.read v x = some (y v) := by
        intro h'
        have eq := (D.correct D.pole ⟨x,hx⟩).symm.trans (h' D.pole)
        exact h (congrArg Subtype.val (Option.some.inj eq))
      rw [weight, if_neg hz, zero_mul]
    · rw [D.off x hx, mul_zero]
  · simp

#print axioms decode_ideal

theorem cast_decode (f : X → ℤ) (y : V → Subtype S) :
    D.decode (fun x => (f x : ℝ)) y = (D.decodeInt f y : ℝ) := by
  change (∑ x, (D.weight y x : ℝ) * (f x : ℝ)) = ((∑ x, D.weight y x * f x : ℤ) : ℝ)
  push_cast
  rfl

theorem preserves_grid {M : ℤ} {f : X → ℤ} (h : ∀ x, M ∣ f x) (y : V → Subtype S) :
    M ∣ D.decodeInt f y :=
  dvd_sum fun x _ => dvd_mul_of_dvd_right (h x) _

theorem small_error {f : X → ℝ} {ε : ℝ} (h : ∀ x, |f x| ≤ ε) (y : V → Subtype S) :
    |D.decode f y| ≤ Fintype.card X * ε := by
  change |∑ x, (D.weight y x : ℝ) * f x| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (show (∑ _x : X, ε) ≤ Fintype.card X * ε by simp)
  apply sum_le_sum
  intro x _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (D.weight_le y x)).trans (h x)

theorem clears_denominator {d : ℕ} {f : X → ℝ} {a : X → ℤ}
    (h : ∀ x, d * f x = (a x : ℝ)) (y : V → Subtype S) :
    d * D.decode f y = (D.decodeInt a y : ℝ) := by
  rw [← cast_decode]
  have e : (d : ℝ) • f = (fun x => (a x : ℝ)) := by funext x; exact h x
  rw [← e, map_smul]
  rfl

/-- Decoding applies the same integer matrix to both errors. It preserves
the divisible grid and bounds the maximum residual at every output entry. -/
theorem two_error {B' E : X → ℝ} {G : X → ℤ} {M : ℤ} {ε : ℝ}
    (split : ∀ x, D.B x = B' x + (G x : ℝ) + E x)
    (grid : ∀ x, M ∣ G x) (small : ∀ x, |E x| ≤ ε) (y : V → Subtype S) :
    (D.diagonal y : ℝ) = D.decode B' y + (D.decodeInt G y : ℝ) + D.decode E y ∧
    M ∣ D.decodeInt G y ∧ |D.decode E y| ≤ Fintype.card X * ε := by
  refine ⟨?_, D.preserves_grid grid y, D.small_error small y⟩
  have h : (fun x => (D.B x : ℝ)) = B' + (fun x => (G x : ℝ)) + E := funext split
  rw [← D.decode_ideal, ← cast_decode, h, map_add, map_add, Pi.add_apply,
    Pi.add_apply, cast_decode]

#print axioms clears_denominator
#print axioms two_error
end Decoder

namespace Lattice
variable {Λ I A V : Type} [AddCommGroup Λ] [DecidableEq Λ] [Fintype I] [DecidableEq I]
  [AddCommGroup A] [Fintype A] (T : Finset Λ) (step : I → Λ)
  (P : Check T step → I → Equiv.Perm A) (σ : State T step A → Bool)
  (pole : V) (g : V → Λ →+ ℝ) (peak : V → I)
  (top : ∀ v i, i ≠ peak v → g v (step i) < g v (step (peak v)))

/-- All poles read the same signed lattice tensor. They may use different
chambers, with different sets of incoming coordinates. -/
def outerDecoder : Decoder V (Edge T step → A)
    (fun w => ∃ B, Code T step P B ∧ boundary T step B = w) :=
  Decoder.ofEquiv pole
    (Y := fun v => Input T step (peak v) → A)
    (fun v w p => w (embed T step (peak v) p))
    (fun v => chamber T step (peak v) P (g v) (top v))
    (fun _ _ => rfl) (coefficient T step P σ)
    (fun w h => by
      by_contra ne
      exact h ((nonzero T step (peak pole) P (g pole) (top pole) σ w).mp ne))
    (by
      rintro _ ⟨B,h,rfl⟩
      rw [on_support T step (peak pole) P (g pole) (top pole) σ h]
      split <;> simp)

theorem outer_diagonal (y : V → Words T step P) :
    (outerDecoder T step P σ pole g peak top).decodeInt (coefficient T step P σ) y =
      if ∀ v, y v = y pole then 1 else 0 :=
  congrFun (outerDecoder T step P σ pole g peak top).decode_ideal y

#print axioms outer_diagonal
end Lattice
end ATG.Boundary
