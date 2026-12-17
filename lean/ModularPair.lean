import ModularMatrix
import PrecisionRatePoint

/-! Every modular spectral point on two sites is the rank evaluation.
Only direct sums of the multiplicative unit are needed to determine it. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open ATG.ModOrder ATG.Geo Matrix

theorem pair_value (P : ModularPoint Bool) (X : Based Bool) :
    P.Φ X = (boolMatrix X).rank := by
  let n := (boolMatrix X).rank
  let U := pointProd (fun _ : Empty => X)
  let D := pointSum (fun _ : Fin n => U)
  let e (t : Bool) : Fin n ≃ D.axis t :=
    { toFun := fun i => ⟨i,fun k => k.elim⟩
      invFun := Sigma.fst
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i,v⟩
        exact congrArg (Sigma.mk i) (funext fun k => k.elim) }
  have unit : (boolMatrix D).submatrix (e true) (e false) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    let z : Key D.axis := boolKeys D.axis (e true i,e false j)
    change D.entries z = _
    unfold D pointSum
    dsimp only
    split
    · rename_i h
      have hi : i = h.choose.1 := congrArg Sigma.fst (h.choose_spec true)
      have hj : j = h.choose.1 := congrArg Sigma.fst (h.choose_spec false)
      rw [if_pos (hi.trans hj.symm)]
      simp [U,pointProd]
    · rename_i no
      symm
      apply if_neg
      rintro rfl
      exact no ⟨⟨i,fun _ k => k.elim⟩,by intro t; cases t <;> rfl⟩
  have rank : (boolMatrix D).rank = (boolMatrix X).rank := by
    rw [← Matrix.rank_submatrix _ (e true) (e false),unit,rank_one,Fintype.card_fin]
  have val : P.Φ X = P.Φ D :=
    le_antisymm (P.mono ((bool_rel_iff _ _).mpr rank.ge))
      (P.mono ((bool_rel_iff _ _).mpr rank.le))
  rw [val]
  simp [D,P.sum,U,P.product,n]

theorem pair_unique (P Q : ModularPoint Bool) : P = Q := by
  have eq : P.Φ = Q.Φ := funext fun X => (P.pair_value X).trans (Q.pair_value X).symm
  cases P
  cases Q
  cases eq
  rfl

#print axioms pair_value
#print axioms pair_unique
end ATG.Precision.ModularPoint
