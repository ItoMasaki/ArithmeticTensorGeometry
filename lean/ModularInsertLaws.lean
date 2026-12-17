import ModularInsert

/-! An inserted spectator preserves products exactly. For a direct
sum the new leg may carry the common tag. Forgetting this tag is a
modular restriction, giving subadditivity before renormalization. -/
noncomputable section
namespace ATG.Precision
open ATG.ModOrder
variable {ι : Type}

theorem ModularPoint.addSite_product [Fintype ι] [DecidableEq ι]
    (P : ModularPoint (Option ι)) {J : Type} [Fintype J]
    (X : J → Based ι) :
    P.Φ (addSite (pointProd X)) = ∏ j, P.Φ (addSite (X j)) := by
  let Y j := addSite (X j)
  let e (a : Option ι) : (addSite (pointProd X)).axis a ≃ (pointProd Y).axis a :=
    match a with
    | some _ => Equiv.refl _
    | none => Equiv.ofUnique Unit (J → Unit)
  exact (P.congr (X := addSite (pointProd X)) (Y := pointProd Y) e (fun _ => rfl)).trans
    (P.product Y)

section
variable {J : Type} (X : J → Based ι)

private theorem tag_eq (i : ι) {u v : Σ j, Key (X j).axis}
    (h : ∀ a : ι, (⟨u.1,u.2 a⟩ : Σ j, (X j).axis a) = ⟨v.1,v.2 a⟩) :
    u = v := by
  obtain ⟨j,x⟩ := u
  obtain ⟨k,z⟩ := v
  have same : j = k := (Sigma.mk.inj (h i)).1
  subst k
  exact congrArg (Sigma.mk j) (funext fun a => eq_of_heq (Sigma.mk.inj (h a)).2)

variable [Fintype J] [Nonempty ι]

private def packSum (i : ι) (y : Key (pointSum X).axis) :
    Key (pointSum fun j => addSite (X j)).axis
  | none => ⟨(y i).1,()⟩
  | some a => y a

private theorem packSum_value (i : ι) (y : Key (pointSum X).axis) :
    (pointSum fun j => addSite (X j)).entries (packSum X i y) =
      (pointSum X).entries y := by
  unfold pointSum
  dsimp only
  split
  · rename_i full
    split
    · rename_i old
      have eq : (⟨full.choose.1, fun a => full.choose.2 (some a)⟩ : Σ j, Key (X j).axis) =
          old.choose := by
        exact tag_eq X i fun a =>
          (full.choose_spec (some a)).symm.trans (old.choose_spec a)
      exact congrArg (fun u : Σ j, Key (X j).axis => (X u.1).entries u.2) eq
    · rename_i no
      exact (no ⟨⟨full.choose.1,fun a => full.choose.2 (some a)⟩,
        fun a => full.choose_spec (some a)⟩).elim
  · rename_i no
    split
    · rename_i old
      obtain ⟨⟨j,x⟩,hx⟩ := old
      let u : Key (addSite (X j)).axis := fun a => match a with
        | none => ()
        | some a => x a
      apply False.elim
      apply no
      refine ⟨⟨j,u⟩,?_⟩
      intro a
      cases a with
      | none =>
        have eq : (y i).1 = j := congrArg Sigma.fst (hx i)
        exact Sigma.ext eq HEq.rfl
      | some a => exact hx a
    · rfl

private theorem packSum_cover (i : ι) (v : Key (pointSum fun j => addSite (X j)).axis)
    (h : (pointSum fun j => addSite (X j)).entries v ≠ 0) :
    v ∈ Set.range (packSum X i) := by
  unfold pointSum at h
  dsimp only at h
  split at h
  · rename_i full
    refine ⟨fun a => v (some a),?_⟩
    funext a
    cases a with
    | some a => rfl
    | none =>
      refine Sigma.ext ?_ ?_
      · exact (congrArg Sigma.fst (full.choose_spec (some i))).trans
          (congrArg Sigma.fst (full.choose_spec none)).symm
      · exact heq_of_eq (Subsingleton.elim (α := Unit) _ _)
  · exact (h rfl).elim

open scoped Classical in
/-- Recover the new direct sum by testing one old tag against the
spectator's tag. No branch needs to be inhabited. -/
theorem pointSum_addSite_entry (i : ι)
    (u : Key (pointSum fun j => addSite (X j)).axis) :
    (pointSum fun j => addSite (X j)).entries u =
      (pointSum X).entries (fun a => u (some a)) *
        (if (u none).1 = (u (some i)).1 then 1 else 0) := by
  split
  · rename_i same
    rw [mul_one]
    have eq : packSum X i (fun a => u (some a)) = u := by
      funext a
      cases a with
      | some a => rfl
      | none => exact Sigma.ext same.symm (heq_of_eq (Subsingleton.elim (α := Unit) _ _))
    exact (congrArg (pointSum fun j => addSite (X j)).entries eq.symm).trans
      (packSum_value X i _)
  · rename_i ne
    rw [mul_zero]
    by_contra nz
    obtain ⟨v,rfl⟩ := packSum_cover X i u nz
    exact ne rfl

private def sumSiteExtension (i : ι) :
    SiteExtension Function.Embedding.some (pointSum X) (pointSum X)
      (addSite (pointSum X)) (pointSum fun j => addSite (X j)) where
  read _ := id
  target_value _ := rfl
  pack := packSum X i
  decode _ := id
  recover _ _ := rfl
  supply_value := packSum_value X i
  cover := packSum_cover X i

variable [Fintype ι] [DecidableEq ι]

theorem addSite_sum_rel : addSite (pointSum X) ≤ pointSum (fun j => addSite (X j)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (sumSiteExtension X i).mono le_rfl

theorem ModularPoint.addSite_sum_le (P : ModularPoint (Option ι)) (X : J → Based ι) :
    P.Φ (addSite (pointSum X)) ≤ ∑ j, P.Φ (addSite (X j)) :=
  (P.mono (addSite_sum_rel X)).trans_eq (P.sum _)

end

#print axioms ModularPoint.addSite_product
#print axioms pointSum_addSite_entry
#print axioms addSite_sum_rel
#print axioms ModularPoint.addSite_sum_le
end ATG.Precision
