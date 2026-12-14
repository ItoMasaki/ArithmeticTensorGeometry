import LiftSharedRec
import LiftSharedMaps

noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Lift ATG.Radix Finset
variable {ι P : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype P]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {b : ℕ} {Y : Tensor B} (unit : ∃ y, Y y = 1)

def atKey (N : Fin b → Key A → ℝ) (x : Out A b) (i : Fin b) : ℝ := N i (fun k => x k i)

variable (S : Schedule P) (v : Out A b → Values (Fin b) P) (N : Fin b → Key A → ℝ)
    (planes : ∀ t q, Disjoint t q → ∀ p, OnBlock Y (t ∪ q) (fun x => (v x t q p : ℝ)))

include unit planes

theorem walk_maps (g : ℕ) (s : Finset (Fin b)) (d : ℤ) :
    OnBlock Y s (fun x => S.walk (v x) (atKey N x) g s d) := by
  induction g generalizing s d with
  | zero =>
    simp only [Schedule.walk]
    exact OnBlock.residual unit s _ N
  | succ g ih =>
    simp only [Schedule.walk]
    by_cases keep : s.card ≤ S.cut
    · simp only [if_pos keep]
      exact OnBlock.residual unit s _ N
    simp only [if_neg keep]
    by_cases tiny : d < ((S.M+S.h*(S.r-1) : ℕ) : ℤ)
    · simp only [if_pos tiny]
      exact OnBlock.zero Y s
    simp only [if_neg tiny]
    apply OnBlock.sum
    intro t ht
    dsimp only
    by_cases gone : t.card < S.r
    · simp only [if_pos gone]
      exact OnBlock.zero Y s
    simp only [if_neg gone]
    apply OnBlock.sum
    intro q hq
    apply OnBlock.sum
    intro p _
    have hs := mem_powerset.mp ht
    have hq' := mem_powerset.mp hq
    have dis : Disjoint t q := disjoint_sdiff_self_right.mono_right hq'
    have both := union_subset hs (hq'.trans sdiff_subset)
    have rem : (s \ t) \ q = s \ (t ∪ q) := by ext; simp; tauto
    simp only [rem]
    exact OnBlock.split both (planes t q dis p) (ih _ _)

theorem start_maps (g : ℕ) (s : Finset (Fin b)) (d : ℤ) :
    OnBlock Y s (fun x => S.start (v x) (atKey N x) g s d) := by
  unfold Schedule.start
  apply OnBlock.sum
  intro t ht
  apply OnBlock.sum
  intro p _
  have a := planes ∅ t (by simp) p
  rw [empty_union] at a
  exact OnBlock.split (mem_powerset.mp ht) a (walk_maps unit S v N planes g _ _)

#print axioms walk_maps
#print axioms start_maps
end ATG.Shared
