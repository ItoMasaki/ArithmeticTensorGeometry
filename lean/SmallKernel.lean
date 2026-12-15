import SmallCoordinates
import SmallImage

/-! Integer annihilators with entries in {-1,0,1}. The codimension is
taken in the real coordinate space, after imposing the integer constraint
on the generators. -/
noncomputable section
namespace ATG.Slices
open ATG.ModOrder Finset Module

variable {D J : Type}

def Ternary (v : D → ℤ) : Prop := ∀ a, |v a| ≤ 1

theorem Ternary.height {v : D → ℤ} (hv : Ternary v) (a : D) :
    Height 0 (v a : ℚ) := by
  refine ⟨?_,v a,by simp⟩
  rw [pow_zero]
  exact_mod_cast hv a

variable [Fintype D]

def Annihilates (f : J → D → ℚ) (v : D → ℤ) : Prop :=
  ∀ j, (∑ a, (v a : ℚ) * f j a) = 0

def smallVectors (f : J → D → ℚ) : Set (D → ℝ) :=
  {x | ∃ v : D → ℤ, Ternary v ∧ Annihilates f v ∧ (fun a => (v a : ℝ)) = x}

def smallSpan (f : J → D → ℚ) : Submodule ℝ (D → ℝ) :=
  Submodule.span ℝ (smallVectors f)

def smallCodim (f : J → D → ℚ) : ℕ := finrank ℝ ((D → ℝ) ⧸ smallSpan f)

theorem smallCodim_add (f : J → D → ℚ) :
    smallCodim f + finrank ℝ (smallSpan f) = Fintype.card D := by
  rw [smallCodim, Submodule.finrank_quotient_add_finrank, Module.finrank_pi]

theorem smallSpan_annihilates (f : J → D → ℚ) (x : D → ℝ) (hx : x ∈ smallSpan f)
    (j : J) : (∑ a, x a * (f j a : ℝ)) = 0 := by
  refine Submodule.span_induction (p := fun y _ => (∑ a, y a * (f j a : ℝ)) = 0)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v,_,hv,rfl⟩
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] using
      congrArg (fun q : ℚ => (q : ℝ)) (hv j)
  · simp
  · intro y z _ _ hy hz
    simp only [Pi.add_apply, add_mul, sum_add_distrib, hy, hz, add_zero]
  · intro c y _ hy
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hy, mul_zero]

#print axioms Ternary.height
#print axioms smallCodim_add
#print axioms smallSpan_annihilates
end ATG.Slices
