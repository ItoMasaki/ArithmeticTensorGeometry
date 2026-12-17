import GeoJointDuality
import GeoJointScale
import GeoFourTarget

/-! Every modular comparison has a branch distribution that serves
all four singleton cuts and any one specified balanced direction.
The distribution may depend on the choice of balanced cut. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Partition ATG.Precision Finset

def jointFace (L : Finset (Fin 4)) : Finset (Finset (Fin 4)) :=
  cuts.filter fun M => M.card = 1 ∨ M = L

variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [Nonempty I]
    {T : B → Finset (Fin 4)} {t : B → ℕ} {S : I → Finset (Fin 4)}
    {x : I → ℕ} {k : ℕ}

/-- One common distribution for every probability mixture on this face. -/
theorem four_joint_face (L : Finset (Fin 4)) (two : L.card = 2) (left : 0 ∈ L)
    (rel : target T t ≤ supply S x k) :
    ∃ p ∈ stdSimplex ℝ I, ∀ j : ↥cuts, j.val.card = 1 ∨ j.val = L →
      0 ≤ rowSurplus (cutPayoff cuts T t S x k) p j := by
  have mem : L ∈ jointFace L :=
    mem_filter.mpr ⟨(mem_cuts_iff L).mpr (.inr ⟨two,left⟩),.inr rfl⟩
  letI : Nonempty (↥(jointFace L)) := ⟨⟨L,mem⟩⟩
  have all : ∀ q ∈ stdSimplex ℝ (↥(jointFace L)),
      0 ≤ jointMargin (cutPayoff (jointFace L) T t S x k) q := by
    intro q hq
    obtain ⟨P,scale,widths,active⟩ := realize_joint (D := jointFace L)
      (filter_subset _ cuts) hq
    have one : P.OneBalanced := by
      refine ⟨L,two,left,fun M pos card => .inl ?_⟩
      exact (mem_filter.mp (active M pos)).2.resolve_left (by omega)
    have margin := joint_margin_eq _ hq P (by rw [scale]; exact one_pos)
      (fun s => by rw [scale,one_mul]; exact widths s) T t S x k
    rw [scale,one_mul] at margin
    exact margin ▸ sub_nonneg.mpr (four_quote P one rel)
  obtain ⟨p,hp,rows⟩ := (joint_threshold_iff _ 0).mp all
  exact ⟨p,hp,fun j h => rows ⟨j.val,mem_filter.mpr ⟨j.property,h⟩⟩⟩

/-- A strictly negative margin on just five directions suffices to
exclude the comparison. -/
theorem four_joint_face_obstruction (L : Finset (Fin 4)) (two : L.card = 2) (left : 0 ∈ L)
    {q : ↥(jointFace L) → ℝ} (hq : q ∈ stdSimplex ℝ (↥(jointFace L)))
    (gap : jointMargin (cutPayoff (jointFace L) T t S x k) q < 0) :
    ¬ target T t ≤ supply S x k := by
  intro rel
  obtain ⟨p,hp,rows⟩ := four_joint_face L two left rel
  apply (not_le_of_gt gap)
  refine joint_lower _ hq hp fun j => ?_
  obtain ⟨mem,h⟩ := mem_filter.mp j.property
  exact rows ⟨j.val,mem⟩ h

#print axioms four_joint_face
#print axioms four_joint_face_obstruction
end ATG.Geo
