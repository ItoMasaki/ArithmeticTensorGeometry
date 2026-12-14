import LiftTailPack
import LiftTailWide

/-! The same repetition threshold works for all depths. The finite
family of smaller depths shares an eventual bound. At larger depths
the history space can hold an exact dense representation. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift ATG.Radix Finset Filter

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike K]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {Y : Tensor B} {D : ℕ}

theorem all_depths (hd : 2 ≤ D) (even : 2 ∣ D) (unit : ∃ y, Y y = 1)
    (integral : ∀ z, ∃ y : ℤ, Y z = y)
    (X : Key A → ℝ) (comparison : ConstantCopies Y (fun x => (X x : K)))
    (H₀ a G e J : ℕ) (ha : 4*(H₀+1) ≤ D^a)
    (dim : Fintype.card (Key A) ≤ D^G)
    (card : Fintype.card (Key B) ≤ D^e) (supply : ∀ z, |(Y z : ℝ)| ≤ (D : ℝ)^J) :
    ∃ L : ℕ, ∀ C : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (g : ℕ) (N : Key A → ℝ) (Z T : Key A → ℤ)
      (r h M cut q : ℕ),
      (∀ x, (Z x : ℝ) = X x + N x) →
      (∀ x, ∃ z : ℤ, (D : ℝ)^h * X x = z) →
      (∀ x, |N x| ≤ ((D : ℝ)^q)⁻¹) →
      0 < q → M ≤ H₀*b → b ≤ g*r → h*(r-1) ≤ H₀*b → (H₀+H₀+2+(1+e+J)+(C+a+(G+1)))*b ≤ q*(cut+1) →
      ∃ V : Slots b g H₀ → Out A b → ℝ,
        (∀ j, Rep (power Y b) (V j)
          (2^(3*b)*(Fintype.card (Key A)+1)^(cut+M/q)) (L*b)) ∧
        ∀ x : Out A b, ∃ z : ℤ,
          |powK (fun u => (Z u : ℝ) + (D : ℝ)^q * T u) b x -
            ((2 : ℝ)^M * z + ∑ j, V j x)| ≤ ((D : ℝ)^(C*b))⁻¹ := by
  obtain ⟨L,run⟩ := bounded_resources hd even unit integral X comparison H₀ a G e J ha card supply
  refine ⟨max L H₀,fun C => ?_⟩
  let small := {g : ℕ // 2+2*g < Fintype.card (Key A)}
  have fin : Finite small := Finite.of_injective
    (fun g : small => (⟨g.val,by have := g.property; omega⟩ : Fin (Fintype.card (Key A))))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  have ready := eventually_all.mpr (fun g : small => run C g.val (g.property.le.trans dim))
  filter_upwards [ready] with b plans
  intro g N Z T r h M cut q split grid noise hq hm fuel den prec
  by_cases few : 2+2*g < Fintype.card (Key A)
  · obtain ⟨V,rep,err⟩ := plans ⟨g,few⟩ N Z T r h M cut q split grid noise hq hm fuel den prec
    exact ⟨V,fun j => (rep j).mono le_rfl (Nat.mul_le_mul_right b (le_max_left _ _)),err⟩
  let f := fun x : Out A b => ∏ i, (Z (fun k => x k i) + (D:ℤ)^q * T (fun k => x k i))
  obtain ⟨V,rep,eq⟩ := wide unit (le_of_not_gt few) hm f
  refine ⟨V,fun j => (rep j).mono (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_right b (le_max_right _ _)),
    fun x => ?_⟩
  obtain ⟨z,hz⟩ := eq x
  refine ⟨z,?_⟩
  rw [← hz]
  simp only [f,powK,Int.cast_prod,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    sub_self,abs_zero]
  positivity

#print axioms all_depths
end ATG.Shared.Budgeted
