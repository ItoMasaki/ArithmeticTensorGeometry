import SignedPermutation

/-! One local tensor acting on any number of boundary input columns. -/
noncomputable section
namespace ATG.Signed
open Finset ATG.Dyadic

private theorem expand_energy {m n c : Type} [Fintype m] [Fintype n] [Fintype c]
    (A : Matrix m n ℝ) (B : Matrix n c ℝ) :
    energy (A * B) = ∑ j, ∑ x, ∑ y, (∑ i, A i x * A i y) * (B x j * B y j) := by
  unfold energy
  refine sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => ?_
  ring

variable {ι κ c : Type} [Fintype ι] [Fintype κ] [Fintype c]
  [DecidableEq ι] [DecidableEq κ]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
  {Y : κ → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]

/-- For each fixed incoming matrix B, a fresh local draw scales its
mean squared Frobenius norm by the local energy per input word. -/
theorem propagate (A : Matrix (Word Y) (Word X) ℝ) (B : Matrix (Word X) c ℝ) :
    (∑ s : Draw X × Draw Y, energy (twistBoth A s * B)) /
      (Fintype.card (Draw X × Draw Y) : ℝ) =
    (energy A / (Fintype.card (Word X) : ℝ)) * energy B := by
  simp_rw [expand_energy]
  rw [sum_comm, sum_div]
  conv_rhs => rhs; unfold energy
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, sum_div, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, sum_div]
  simp_rw [← sum_mul, mul_div_right_comm, gram_mean_both]
  simp [ite_mul, sq]

#print axioms propagate
end ATG.Signed
