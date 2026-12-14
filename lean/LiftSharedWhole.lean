import LiftSharedHigh

noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Lift ATG.Radix Finset
variable {ι P : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype P]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {b : ℕ} {Y : Tensor B} (unit : ∃ y, Y y = 1)


variable (S : Schedule P) (v : Out A b → Values (Fin b) P) (N : Fin b → Key A → ℝ)
    (planes : ∀ t q, Disjoint t q → ∀ p, OnBlock Y (t ∪ q) (fun x => (v x t q p : ℝ)))


def atInt (Z : Fin b → Key A → ℤ) (x : Out A b) (i : Fin b) := Z i (fun k => x k i)

include unit planes in
theorem whole_maps (hd : 2 ≤ S.D) (Q g : ℕ) (Z H : Fin b → Key A → ℤ) :
    ∃ m h, Rep (power Y b) (fun x : Out A b =>
      S.whole hd Q g (v x) (atKey N x) (atInt Z x) (atInt H x)) m h := by
  apply OnBlock.full
  unfold Schedule.whole
  apply OnBlock.sum
  intro p _
  let c : Fin b → Key A → ℝ := fun i k =>
    (coeff (Z i k) (Schedule.digit hd S.M (H i k)) (p i) : ℝ)
  have r := OnBlock.residual unit (activePos p) 1 c
  simp only [one_mul] at r
  exact OnBlock.split (subset_univ _) r (start_maps unit S v N planes g _ _)

#print axioms whole_maps
end ATG.Shared
