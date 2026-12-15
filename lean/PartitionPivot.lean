import ModOrder
import SmallKernel

/-! Eliminate site zero with a single ternary vector, then restrict
the other three sites to a common subset of the alphabet. -/
noncomputable section
namespace ATG.Partition
open ATG.ModOrder ATG.Slices Finset

variable {D : Type} {U : Finset D}

/-- The first coordinate is summed over the entire alphabet. -/
def put (z : D) (x : Fin 3 → ↥U) : Fin 4 → D :=
  Fin.cons (α := fun _ => D) z (fun i => (x i).val)

variable [Fintype D]

def pivot (U : Finset D) (v : D → ℤ) (Y : Tensor (fun _ : Fin 4 => D)) :
    Tensor (fun _ : Fin 3 => ↥U) :=
  fun x => ∑ z, (v z : ℚ) * Y (put z x)

/-- Ternary weights preserve divisibility by the original modulus.
The sum of the absolute errors pays for at most one alphabet. -/
theorem pivot_accuracy {X Y : Tensor (fun _ : Fin 4 => D)} {p q : ℕ}
    (acc : Accuracy (p + q) X Y) (size : Fintype.card D ≤ 2^p)
    {v : D → ℤ} (small : Ternary v) (U : Finset D) :
    Accuracy q (pivot U v X) (pivot U v Y) := by
  intro x
  choose g l hg hl eq using fun z => acc (put z x)
  refine ⟨∑ z, (v z : ℚ) * g z, ∑ z, (v z : ℚ) * l z, ?_,?_,?_⟩
  · apply High.sum
    intro z
    exact High.scale (a := 0) (by simpa using (hg z).mono (show q ≤ p+q by omega))
      (small.height _)
  · exact Low.sum size fun z => Low.scale (a := 0) (b := p+q)
      (by simpa using hl z) (small.height _)
  · simp only [pivot,eq,mul_add,sum_add_distrib]

#print axioms pivot_accuracy
end ATG.Partition
