import LiftRadixComplete
import LiftExponent

noncomputable section
namespace ATG.Radix
open ATG.Lift Finset

variable {b H q M D C a : ℕ}

theorem survivor_count (hq : 0 < q) (hm : M ≤ H*b) :
    (survivors (Fin b) M q).card ≤ (4*(H+1))^b := by
  let code : ↥(survivors (Fin b) M q) → ExponentPlan b H := fun p =>
    ⟨fun i => place q (p.val i), (le_of_lt (mem_filter.mp p.property).2).trans hm⟩
  have inj : Function.Injective code := by
    intro p r he
    apply Subtype.ext
    funext i
    have h := congrFun (congrArg ExponentPlan.val he) i
    change place q (p.val i) = place q (r.val i) at h
    apply Fin.ext
    unfold place at h
    split_ifs at h <;> omega
  simpa using (Fintype.card_le_of_injective code inj).trans (exponent_count b H)

theorem final_error (hd : 2 ≤ D) (hq : 0 < q) (hm : M ≤ H*b) (charge : 4*(H+1) ≤ D^a) :
    ((survivors (Fin b) M q).card : ℝ) * ((D : ℝ)^((C+a)*b))⁻¹ ≤
      ((D : ℝ)^(C*b))⁻¹ := by
  have pos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have bound := (survivor_count hq hm).trans (Nat.pow_le_pow_left charge b)
  have real : ((survivors (Fin b) M q).card : ℝ) ≤ (D : ℝ)^(a*b) := by
    rw [pow_mul]
    exact_mod_cast bound
  refine (mul_le_mul_of_nonneg_right real (by positivity)).trans ?_
  rw [add_mul,pow_add]
  exact le_of_eq (by field_simp; ring)

#print axioms survivor_count
#print axioms final_error
end ATG.Radix
