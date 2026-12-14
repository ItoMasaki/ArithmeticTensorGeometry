import PrecisionLift
import Mathlib.Analysis.RCLike.Basic

/-! Finite restrictions with explicit budgets for copy count and coefficient
magnitude. One common copy index is used by every site. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K]
  {A B : ι → Type} [∀ i, Fintype (B i)] {J : Type} [Fintype J]

abbrev Local (K : Type) (A B : ι → Type) (J : Type) :=
  (i : ι) → J → A i → B i → K

def runK (f : Local K A B J) (Y : Tensor B) : Data K A :=
  fun x => ∑ j, ∑ y : Key B, (∏ i, f i j (x i) (y i)) * (Y y : K)

def powK (Z : Data K A) (n : ℕ) : Data K (Axis A n) :=
  fun x => ∏ j, Z (fun i => x i j)

def Rep (Y : Tensor B) (U : Data K A) (m h : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : Local K A B J), Fintype.card J ≤ m ∧
    (∀ i j x y, ‖f i j x y‖ ≤ 2^h) ∧ runK f Y = U

theorem Rep.mono {Y : Tensor B} {U : Data K A} {m h m' h' : ℕ}
    (p : Rep Y U m h) (hm : m ≤ m') (hh : h ≤ h') : Rep Y U m' h' := by
  obtain ⟨J,_,f,size,bound,eq⟩ := p
  exact ⟨J,inferInstance,f,size.trans hm,fun i j x y =>
    (bound i j x y).trans (pow_le_pow_right₀ (by norm_num) hh),eq⟩

#print axioms Rep.mono
end ATG.Lift
