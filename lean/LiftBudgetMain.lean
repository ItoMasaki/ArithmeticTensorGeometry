import LiftBudgetUniform
import LiftBudgetPack

/-! Generation-uniform per-slot resources. L is selected before g and C.
The starting repetition count and the discard rate can depend on g. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift ATG.Radix Finset Filter

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike K]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {Y : Tensor B} {D : ℕ}

theorem uniform_resources (hd : 2 ≤ D) (even : 2 ∣ D) (unit : ∃ y, Y y = 1)
    (integral : ∀ z, ∃ y : ℤ, Y z = y)
    (X : Key A → ℝ) (comparison : ConstantCopies Y (fun x => (X x : K)))
    (H₀ : ℕ) :
    ∃ L : ℕ, ∀ C g : ℕ, ∃ β : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (N : Key A → ℝ) (Z T : Key A → ℤ)
      (r h M cut q : ℕ),
      (∀ x, (Z x : ℝ) = X x + N x) →
      (∀ x, ∃ z : ℤ, (D : ℝ)^h * X x = z) →
      (∀ x, |N x| ≤ ((D : ℝ)^q)⁻¹) →
      0 < q → M ≤ H₀*b → b ≤ g*r → h*(r-1) ≤ H₀*b → β*b ≤ q*(cut+1) →
      ∃ V : Slots b g H₀ → Out A b → ℝ,
        (∀ j, Rep (power Y b) (V j)
          (2^(3*b)*(Fintype.card (Key A)+1)^(cut+M/q)) (L*b)) ∧
        ∀ x : Out A b, ∃ z : ℤ,
          |powK (fun u => (Z u : ℝ) + (D : ℝ)^q * T u) b x -
            ((2 : ℝ)^M * z + ∑ j, V j x)| ≤ ((D : ℝ)^(C*b))⁻¹ := by
  obtain ⟨l,k,plan⟩ := uniform_rows hd even unit integral X comparison H₀
  let n := Fintype.card ι
  refine ⟨D*(H₀+4*(n*k)+4),fun C g => ?_⟩
  obtain ⟨F,β,run⟩ := plan C g
  refine ⟨β,?_⟩
  filter_upwards [run,polynomial g n F,eventually_ge_atTop 1,
    eventually_ge_atTop (l*(g+1))] with b build poly hb over
  intro N Z T r h M cut q split grid small hq hm fuel hr pay
  let S := control ι D M h r cut (k*(b+1)) (F*b)
  let paths := S.histories (Fin b) q g
  obtain ⟨v,rows,err⟩ := build N Z T r h M cut q split grid small hq hm fuel hr pay
  let term := fun a (x : Out A b) => S.replayTerm hd (v x) (atKey (fun _ => N) x)
    (atInt (fun _ => Z) x) (atInt (fun _ => T) x) a
  have size : paths.length ≤ Fintype.card (Slots b g H₀)*2^b := by
    have le := slots S g hq hm
    rw [Fintype.card_fun,Fintype.card_fin] at le
    exact le.trans (Nat.mul_le_mul_left _ poly)
  obtain ⟨V,rep,eq⟩ := distribute paths term rows size
  obtain ⟨low,high⟩ := budget (a := Fintype.card (Key A)) (D := D) (k := n*k)
    (cut := cut) (q := q) hm hb over
  refine ⟨V,fun j => (rep j).mono low high,fun x => ?_⟩
  rw [← eq]
  exact err x

#print axioms uniform_resources
end ATG.Shared.Budgeted
