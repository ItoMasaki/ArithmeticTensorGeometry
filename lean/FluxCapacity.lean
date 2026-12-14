import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Constant incoming capacity and finite leg grouping for boundary flux. -/
noncomputable section
namespace ATG.Boundary
open Finset

def bits (A : Type) [Fintype A] : ℝ := Real.log (Fintype.card A) / Real.log 2

theorem bits_nonneg (A : Type) [Fintype A] : 0 ≤ bits A :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos (by norm_num)).le

variable {J K P S : Type}

abbrev Incoming (A : J → Type) (read : J → P → Bool) (p : P) :=
  (j : {j // read j p = true}) → A j.val

/-- The product over an empty group is a singleton. -/
abbrev Grouped (f : J → K) (A : J → Type) (k : K) :=
  (j : {j // f j = k}) → A j.val

/-- Projection data can be grouped without losing the original readings. -/
def repack (f : J → K) (A : J → Type) (read : K → P → Bool) (p : P) :
    Incoming A (fun j => read (f j)) p ≃ Incoming (Grouped f A) read p where
  toFun w k j := w ⟨j.val, by change read (f j.val) p = true; rw [j.property]; exact k.property⟩
  invFun w j := w ⟨f j.val,j.property⟩ ⟨j.val,rfl⟩
  left_inv _ := rfl
  right_inv w := by
    funext k j
    rcases k with ⟨k,hk⟩
    rcases j with ⟨j,hj⟩
    change f j = k at hj
    subst k
    rfl

variable [Fintype J] [DecidableEq J] (A : J → Type) [∀ j, Fintype (A j)]
  [∀ j, Nonempty (A j)]

theorem bits_pi : bits ((j : J) → A j) = ∑ j, bits (A j) := by
  simp only [bits, Fintype.card_pi, Nat.cast_prod, div_eq_mul_inv, ← sum_mul]
  rw [Real.log_prod univ (fun j => (Fintype.card (A j) : ℝ))
    (fun j _ => Nat.cast_ne_zero.mpr (Fintype.card_pos (α := A j)).ne')]

omit [DecidableEq J] in
/-- Every chamber reads exactly log₂ |S| bits by bijectivity. -/
theorem capacity [Fintype S] (read : J → P → Bool)
    (proj : ∀ p, S ≃ Incoming A read p) (p : P) :
    (∑ j, if read j p then bits (A j) else 0) = bits S := by
  classical
  have eq : bits S = bits (Incoming A read p) := by
    unfold bits
    rw [Fintype.card_congr (proj p)]
  rw [eq, ← sum_filter, bits_pi]
  exact sum_subtype (p := fun j => read j p = true) _ (by simp) _

variable [Fintype K] [DecidableEq K]

/-- Any scalar weight constant on the fibers is compatible with grouping. -/
theorem group_weight (f : J → K) (w : K → ℝ) :
    ∑ k, bits (Grouped f A k) * w k = ∑ j, bits (A j) * w (f j) := by
  rw [← Fintype.sum_fiberwise f (fun j => bits (A j) * w (f j))]
  refine sum_congr rfl fun k _ => ?_
  rw [bits_pi, sum_mul]
  exact sum_congr rfl fun j _ => by rw [j.property]

/-- The total bit budget is unchanged, including empty fibers. -/
theorem group_total (f : J → K) :
    ∑ k, bits (Grouped f A k) = ∑ j, bits (A j) := by
  simpa using group_weight A f (fun _ => 1)

/-- The key (location, complete chamber pattern) gives at most
|locations| · 2^|chambers| groups, independently of the number of legs. -/
theorem group_flux {X : Type} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    (x : J → X) (read : J → P → Bool) (p : P) (score : X → ℝ) :
    (∑ k : X × (P → Bool), if k.2 p then
      bits (Grouped (fun j => (x j, read j)) A k) * score k.1 else 0) =
    ∑ j, if read j p then bits (A j) * score (x j) else 0 := by
  simpa only [mul_ite, mul_zero] using
    group_weight A (fun j => (x j, read j))
      (fun k => if k.2 p then score k.1 else 0)

#print axioms repack
#print axioms capacity
#print axioms group_total
#print axioms group_flux
end ATG.Boundary
