import PrecisionRatePoint

/-! A local coordinate selection glues binary diagonals meeting at a
common site. The product bound uses modular monotonicity and the tensor
product law, independently of any geometric realization. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open ATG.ModOrder Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : ModularPoint ι)

/-- All shared labels in a cover meeting at a common site can be
forced to agree by duplicating the local letter at each overlap. -/
theorem diag_cover_le {J : Type} [Fintype J] (S : J → Finset ι) {u : Finset ι}
    (cover : ∀ i, i ∈ u ↔ ∃ j, i ∈ S j) {o : ι} (ho : ∀ j, o ∈ S j) :
    P.Φ (diag u 1) ≤ ∏ j, P.Φ (diag (S j) 1) := by
  let X (j : J) := diag (S j) 1
  let e (i : ι) (x : (diag u 1).axis i) : (pointProd X).axis i :=
    fun j hi => x ((cover i).mpr ⟨j,hi⟩)
  rw [← P.product X]
  apply P.mono
  apply Rel.reindex (pointProd X).dyadic e
  intro z
  rw [diag_entry]
  change _ = ∏ j, (diag (S j) 1).entries (fun i hi => z i ((cover i).mpr ⟨j,hi⟩))
  simp only [diag_entry]
  let ok (j : J) := ∀ i k (hi : i ∈ S j) (hk : k ∈ S j),
    z i ((cover i).mpr ⟨j,hi⟩) = z k ((cover k).mpr ⟨j,hk⟩)
  letI : DecidablePred ok := fun _ => Classical.propDecidable _
  refine Eq.trans ?_ (Fintype.prod_boole (p := ok) (M₀ := ℚ)).symm
  split
  · rename_i h
    exact (if_pos (show ∀ j, ok j from fun j i k hi hk =>
      h i k ((cover i).mpr ⟨j,hi⟩) ((cover k).mpr ⟨j,hk⟩))).symm
  rename_i bad
  symm
  apply if_neg
  intro h
  apply bad
  intro i k hi hk
  obtain ⟨a,ha⟩ := (cover i).mp hi
  obtain ⟨b,hb⟩ := (cover k).mp hk
  exact (h a i o ha (ho a)).trans (h b o k (ho b) hb)

/-- Submultiplicativity on intersecting supports. -/
theorem diag_union_le {s t : Finset ι} (h : (s ∩ t).Nonempty) :
    P.Φ (diag (s ∪ t) 1) ≤ P.Φ (diag s 1) * P.Φ (diag t 1) := by
  obtain ⟨o,ho⟩ := h
  obtain ⟨hs,ht⟩ := mem_inter.mp ho
  let S (b : Bool) := if b then s else t
  have cover (i : ι) : i ∈ s ∪ t ↔ ∃ b, i ∈ S b := by
    rw [mem_union]
    constructor
    · rintro (hi|hi)
      · exact ⟨true,hi⟩
      · exact ⟨false,hi⟩
    · rintro ⟨b,hi⟩
      cases b
      · exact Or.inr hi
      · exact Or.inl hi
  have bound := P.diag_cover_le S cover (o := o) (by rintro (_|_); exact ht; exact hs)
  rw [Fintype.prod_bool] at bound
  exact bound

#print axioms diag_cover_le
#print axioms diag_union_le
end ATG.Precision.ModularPoint
