import CompareLift
import CompareField
import LiftBounds

/-! Spectral comparison and scalar extension in coordinate form,
and the two integral lifting corollaries with the full spectrum. -/
noncomputable section
namespace ATG.Ordinary
open ATG.ModOrder ATG.Precision ATG.Lift Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- The three assertions of spatial:prop:spectral. The point space is
indexed by all finite coordinate tensors up to mutual restriction.
Positive powers use the same C and the family J may be infinite. -/
theorem comparison_and_scalar_extension {K L : Type} [Field K] [Field L]
    (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] (e : K →+* L) :
    IsCompact (Set.range fun f : Points ι K => fun X : Raw ι K => f.val (cls X)) ∧
    (∀ X Y : Raw ι K, X.entry ≠ 0 → Y.entry ≠ 0 →
      (∀ f : Points ι K, f.val (cls X) < f.val (cls Y)) →
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
        (X.tensorPow n).Res ((Y.tensorPow n).copies (Fin C))) ∧
    (∀ {J : Type*} (X : J → Raw ι K),
      Set.range (fun f : Points ι K => fun j => f.val (cls (X j))) =
      Set.range (fun g : Points ι L => fun j => g.val (cls (Raw.map e (X j))))) := by
  refine ⟨compact_on_tensors, ?_, fun X => joint_evaluations e X⟩
  intro X Y _ _ strict
  obtain ⟨C,pos,h⟩ := spectral_comparison strict
  exact ⟨C,pos,fun n _ => h n⟩

variable {K : Type} [RCLike K] {A B : ι → Type}
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  {T : Tensor A} {X : Tensor B}
  {b : ℕ → ℕ} {Z : ∀ m, Data K (Axis A (b m))}

theorem ordinary_integral (ht : IntEntries T) (hx : IntEntries X) (unit : ∃ u, X u = 1)
    (grow : Tendsto b atTop atTop)
    (tests : ∀ᶠ m in atTop, StrictAt evaluate X (Z m))
    (small : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u,
      ‖(power T (b m) u : K) - Z m u‖ ≤ ((2:ℝ)^(q*b m))⁻¹) :
    Rel T X :=
  integral_lift ht hx unit (fixedComparison K A X) grow tests small

theorem grid_integral (ht : IntEntries T) (hx : IntEntries X) (unit : ∃ u, X u = 1)
    {D : ℕ} (hd : 2 ≤ D) (even : 2 ∣ D)
    (grow : Tendsto b atTop atTop) {h : ℕ → ℕ}
    (linear : ∃ H : ℕ, ∀ᶠ m in atTop, h m ≤ H * b m)
    (tests : ∀ᶠ m in atTop, StrictAt evaluate X (Z m))
    (err : ∀ q : ℕ, ∀ᶠ m in atTop, ∀ u, Noise true D (h m) (q*b m)
      (power T (b m) u) (Z m u)) :
    Rel T X :=
  integral_grid_lift ht hx unit (fixedComparison K A X) hd even grow linear tests err

#print axioms comparison_and_scalar_extension
#print axioms ordinary_integral
#print axioms grid_integral
end ATG.Ordinary
