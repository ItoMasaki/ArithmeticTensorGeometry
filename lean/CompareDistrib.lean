import CompareRawMul
import CompareRawAdd

/-! Tensoring a block sum with a fixed factor distributes over
the summands. Contract first in the shared factor to apply linearity
of the block sum without a non-emptiness assumption on the sites. -/
namespace ATG.Ordinary.Raw
open Finset

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem add_mul_res (X Y Z : Raw ι K) :
    ((X+Y)*Z).Res (X*Z+Y*Z) ∧ (X*Z+Y*Z).Res ((X+Y)*Z) := by
  let e : ∀ i, ((X+Y)*Z).axis i ≃ (X*Z+Y*Z).axis i :=
    fun _ => Equiv.sumProdDistrib _ _ _
  constructor
  · refine Res.of_test e fun f => ?_
    simp only [test_mul,test_add,mul_add,sum_add_distrib]
    rfl
  · refine Res.of_test (fun i => (e i).symm) fun f => ?_
    simp only [test_mul,test_add,mul_add,sum_add_distrib]
    rfl

#print axioms add_mul_res
end ATG.Ordinary.Raw
