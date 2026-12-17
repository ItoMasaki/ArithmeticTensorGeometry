import GeoCompare
import MatrixSpectrum
import ModRounding

/-! The modular order on two sites is exactly the rational matrix rank
order. The forward direction passes through the robust diagonal estimate,
while the reverse direction only needs one rational restriction. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder Matrix Finset

def boolKeys (A : Bool → Type) : A true × A false ≃ Key A where
  toFun p
    | true => p.1
    | false => p.2
  invFun x := (x true, x false)
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl

def boolMatrix (X : Based Bool) : Matrix (X.axis true) (X.axis false) ℚ :=
  of fun i j => X.entries (boolKeys X.axis (i,j))

theorem of_boolRestriction {X Y : Based Bool}
    (h : MatrixSpectrum.Restricts (boolMatrix Y) (boolMatrix X)) : X ≤ Y := by
  obtain ⟨A,B,h⟩ := h
  let f : Maps X.axis Y.axis Unit := fun i _ => match i with
    | true => fun x y => A x y
    | false => fun x y => B y x
  apply Rel.of_rational (f := f) X.dyadic Y.dyadic
  funext x
  obtain ⟨⟨u,v⟩,rfl⟩ := (boolKeys X.axis).surjective x
  change _ = boolMatrix X u v
  rw [← h]
  simp only [run,Fintype.sum_unique,Fintype.prod_bool,Matrix.mul_apply,sum_mul]
  rw [← Equiv.sum_comp (boolKeys Y.axis),Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    (show A u i * B j v * boolMatrix Y i j = _ by ring)

private def identityPair (n : ℕ) : Based Bool where
  axis _ := Fin n
  finite _ := inferInstance
  entries z := if z true = z false then 1 else 0
  dyadic := by
    refine ⟨0,fun z => ?_⟩
    dsimp only
    split
    · exact Height.one _
    · exact Height.zero _

private theorem identityPair_eq (n : ℕ) :
    boolMatrix (identityPair n) = (1 : Matrix (Fin n) (Fin n) ℚ) := by
  ext i j
  simp [boolMatrix,identityPair,boolKeys,Matrix.one_apply]

private def minorPair (n : ℕ) : Minor {true} (identityPair n).entries (Fin n) where
  row u _ := u
  col v _ := v
  entry u v := by simp [identityPair,mix]

private def blocksPair (n : ℕ) : Blocks {true} (identityPair n).entries (Fin n) where
  left u i := if i = u true then 1 else 0
  right v i := if i = v false then 1 else 0
  hl _ _ := by split; exact Height.one _; exact Height.zero _
  hr _ _ := by split; exact Height.one _; exact Height.zero _
  entry u v := by simp [identityPair,mix,ite_mul,eq_comm]

/-- Includes rank zero and empty axes. -/
theorem bool_rel_iff (X Y : Based Bool) :
    X ≤ Y ↔ (boolMatrix X).rank ≤ (boolMatrix Y).rank := by
  constructor
  · intro rel
    have left : identityPair (boolMatrix X).rank ≤ X := by
      apply of_boolRestriction
      rw [identityPair_eq]
      exact (MatrixSpectrum.normal _).1
    have right : Y ≤ identityPair (boolMatrix Y).rank := by
      apply of_boolRestriction
      rw [identityPair_eq]
      exact (MatrixSpectrum.normal _).2
    simpa only [Fintype.card_fin] using
      compare (minorPair _) (blocksPair _) (left.trans (rel.trans right))
  · exact fun h => of_boolRestriction ((MatrixSpectrum.restrict_iff _ _).mpr h)

#print axioms of_boolRestriction
#print axioms bool_rel_iff
end ATG.Geo
