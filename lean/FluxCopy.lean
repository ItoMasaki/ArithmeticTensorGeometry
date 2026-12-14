import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic copying tests used in the boundary flux argument.
B indexes blocks and J indexes the sites other than the first site.
All three tests are integral and remain defined on inconsistent inputs. -/
noncomputable section
namespace ATG.Boundary.Copy
open Finset
open scoped Classical

variable {B J : Type} [Fintype B] [Fintype J]

/-- i and p are the first site's reading and auxiliary value. The other
sites use their own readings r and auxiliary values v. Only the first
equation is tested per block. The other two are global zero tests. -/
def valid (i : B → ℤ) (r : B → J → ℤ) (g p : B → ℤ) (v : B → J → ℤ) : Prop :=
  (∀ b, g b = i b + ∑ j, (v b j - p b)) ∧
  (∑ b, (g b ^ 2 - i b ^ 2 - 2 * ∑ j, (r b j * v b j - i b * p b))) = 0 ∧
  (∑ b, ∑ j, (v b j ^ 2 - p b ^ 2)) = 0

def entry (i : B → ℤ) (r : B → J → ℤ) (g p : B → ℤ) (v : B → J → ℤ) : ℤ :=
  if valid i r g p v then 1 else 0

theorem binary (i : B → ℤ) (r : B → J → ℤ) (g p : B → ℤ) (v : B → J → ℤ) :
    entry i r g p v = 0 ∨ entry i r g p v = 1 := by
  unfold entry
  split <;> simp

private theorem vanish {I : Type} [Fintype I] (f : I → ℤ)
    (h : ∑ x, f x ^ 2 = 0) (x : I) : f x = 0 :=
  sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp h x
    (mem_univ x))

theorem valid_iff {i : B → ℤ} {r : B → J → ℤ} (consistent : ∀ b j, r b j = i b)
    (g p : B → ℤ) (v : B → J → ℤ) :
    valid i r g p v ↔ g = i ∧ ∀ b j, v b j = p b := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    have first : ∑ b, (g b - i b) ^ 2 = 0 := by
      refine Eq.trans ?_ h₁
      refine sum_congr rfl fun b _ => ?_
      simp only [consistent, ← mul_sub, ← mul_sum, h b]
      ring
    have ge : g = i := funext fun b => sub_eq_zero.mp (vanish (fun x => g x - i x) first b)
    have zero (b : B) : ∑ j, (v b j - p b) = 0 := by
      have hb := h b
      rw [ge] at hb
      exact (add_right_inj (i b)).mp (hb.symm.trans (add_zero _).symm)
    have second : ∑ b, ∑ j, (v b j - p b) ^ 2 = 0 := by
      refine Eq.trans ?_ h₂
      refine sum_congr rfl fun b _ => ?_
      calc
        _ = ∑ j, ((v b j ^ 2 - p b ^ 2) - 2 * p b * (v b j - p b)) := by
          exact sum_congr rfl fun j _ => by ring
        _ = _ := by rw [sum_sub_distrib, ← mul_sum, zero, mul_zero, sub_zero]
    refine ⟨ge, fun b j => ?_⟩
    have per := (sum_eq_zero_iff_of_nonneg
      (fun b _ => sum_nonneg fun j _ => sq_nonneg (v b j - p b))).mp second b (mem_univ _)
    exact sub_eq_zero.mp (vanish (fun j => v b j - p b) per j)
  · rintro ⟨rfl,h⟩
    simp [valid, h, consistent]

#print axioms valid_iff

theorem copy_indicator {i : B → ℤ} {r : B → J → ℤ} (consistent : ∀ b j, r b j = i b)
    (g p : B → ℤ) (v : B → J → ℤ) :
    entry i r g p v =
      (if g = i then 1 else 0) * (if ∀ b j, v b j = p b then 1 else 0) := by
  unfold entry
  rw [valid_iff consistent]
  split_ifs <;> simp_all

variable {q : ℕ} (i : B → Fin q) (r : B → J → ℤ)
  (consistent : ∀ b j, r b j = (i b).val)

abbrev Outputs :=
  {t : (B → Fin q) × (B → Fin q) × (B → J → Fin q) //
    valid (fun b => (i b).val) r (fun b => (t.1 b).val)
      (fun b => (t.2.1 b).val) (fun b j => (t.2.2 b j).val)}

/-- With q possible symbols per block, exactly one free auxiliary
word remains. q may be taken as 2^h for padded h-bit blocks. -/
def auxiliary : Outputs i r ≃ (B → Fin q) where
  toFun t := t.val.2.1
  invFun p := ⟨(i,p,fun b _ => p b), (valid_iff consistent _ _ _).mpr ⟨rfl,fun _ _ => rfl⟩⟩
  left_inv t := by
    obtain ⟨hg,hv⟩ := (valid_iff consistent _ _ _).mp t.property
    apply Subtype.ext
    refine Prod.ext (funext fun b => Fin.ext ?_) (Prod.ext rfl ?_)
    · exact_mod_cast (congrFun hg b).symm
    · funext b j
      apply Fin.ext
      exact_mod_cast (hv b j).symm
  right_inv _ := rfl

include consistent in
theorem output_count [DecidableEq B] [DecidableEq J] :
    Fintype.card (Outputs i r) = q ^ Fintype.card B := by
  rw [Fintype.card_congr (auxiliary i r consistent), Fintype.card_fun, Fintype.card_fin]

#print axioms binary
#print axioms copy_indicator
#print axioms output_count
end ATG.Boundary.Copy
