import PrecisionModel

/-! A cut of the sites exposes a matrix. A rectangle certificate
partitions its nonzero entries into disjoint all-one blocks. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision

variable {ι : Type} [DecidableEq ι] {A : ι → Type}

def mix (L : Finset ι) (u v : Key A) : Key A := fun i => if i ∈ L then u i else v i

def Cross (L S : Finset ι) : Prop :=
  (∃ i ∈ S, i ∈ L) ∧ ∃ j ∈ S, j ∉ L

structure Minor (L : Finset ι) (X : Tensor A) (α : Type) [DecidableEq α] where
  row : α → Key A
  col : α → Key A
  entry : ∀ i j, X (mix L (row i) (col j)) = if i = j then 1 else 0

structure Blocks (L : Finset ι) (X : Tensor A) (α : Type) [Fintype α] where
  left : Key A → α → ℚ
  right : Key A → α → ℚ
  hl : ∀ x i, Height 0 (left x i)
  hr : ∀ x i, Height 0 (right x i)
  entry : ∀ x y, X (mix L x y) = ∑ i, left x i * right y i

end ATG.Geo
