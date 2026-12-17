import ModularCollapse
import ModularMetric

/-! At distance zero, deleting the spectator preserves the metric
quotient, including all diagonal prices on the old sites. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : ModularPoint (Option ι)) (i : ι)

def deleteDuplicate (h : P.wire none (some i) = 0) : ModularPoint ι :=
  P.collapse i (by rw [P.diag_eq, show P.price _ = 0 from h, Real.rpow_zero])

variable (h : P.wire none (some i) = 0)

theorem deleteDuplicate_price (s : Finset ι) :
    (P.deleteDuplicate i h).price s = P.price (s.map Embedding.some) := by
  unfold price deleteDuplicate
  rw [collapse_diag]

theorem deleteDuplicate_wire (a b : ι) :
    (P.deleteDuplicate i h).wire a b = P.wire (some a) (some b) := by
  rw [wire, deleteDuplicate_price, map_insert, map_singleton]
  rfl

/-- If the spectator belongs to the support, project it onto the
coincident site. This also handles a support containing both copies. -/
theorem deleteDuplicate_image (s : Finset (Option ι)) :
    (P.deleteDuplicate i h).price (s.image (fun a => a.getD i)) = P.price s := by
  rw [deleteDuplicate_price]
  apply P.price_eq_of_image_eq
  have eq (a : Option ι) : P.place (some (a.getD i)) = P.place a := by
    cases a with
    | some _ => rfl
    | none => exact ((P.place_eq _ _).mpr h).symm
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    exact ⟨c,hc,(eq c).symm⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨some (a.getD i),mem_map.mpr ⟨_,mem_image_of_mem _ ha,rfl⟩,eq a⟩

/-- The resulting metric space, with all remaining labels, is unchanged. -/
theorem deleteDuplicate_iso :
    ∃ e : (P.deleteDuplicate i h).Space ≃ᵢ P.Space,
      ∀ a, e ((P.deleteDuplicate i h).place a) = P.place (some a) := by
  let Q := P.deleteDuplicate i h
  let f (x : Q.Space) := P.place (some (surjInv Q.place_surjective x))
  have same (a : ι) : f (Q.place a) = P.place (some a) := by
    apply (P.place_eq _ _).mpr
    rw [← P.deleteDuplicate_wire i h]
    exact (Q.place_eq _ _).mp (surjInv_eq Q.place_surjective _)
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    obtain ⟨a,rfl⟩ := Q.place_surjective x
    obtain ⟨b,rfl⟩ := Q.place_surjective y
    rw [same, same, place_dist, place_dist]
    exact (P.deleteDuplicate_wire i h a b).symm
  have surj : Surjective f := by
    intro y
    obtain ⟨a,rfl⟩ := P.place_surjective y
    cases a with
    | some a => exact ⟨_,same a⟩
    | none => exact ⟨_,(same i).trans ((P.place_eq _ _).mpr h).symm⟩
  exact ⟨⟨Equiv.ofBijective f ⟨iso.injective,surj⟩,iso⟩,same⟩

#print axioms deleteDuplicate_price
#print axioms deleteDuplicate_wire
#print axioms deleteDuplicate_image
#print axioms deleteDuplicate_iso
end ATG.Precision.ModularPoint
