import ModularRank
import GeoLabels
import GeoSupply
import LiftSharedSpectrum

/-! The block factorizations and identity minors for shared labels
give the exact rational ranks of their cut flattenings. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι] (L : Finset ι)

theorem cutRank_blocks {X : Based ι} {α : Type} [Fintype α] [DecidableEq α]
    (m : Minor L X.entries α) (b : Blocks L X.entries α) :
    cutRank L X = Fintype.card α := by
  let M := Matrix.of fun x y : Key X.axis => X.entries (mix L x y)
  change M.rank = _
  apply le_antisymm
  · let A := Matrix.of b.left
    let B := Matrix.of fun a y => b.right y a
    have factor : M = A * B := Matrix.ext fun x y => b.entry x y
    rw [factor]
    exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  · have idt : M.submatrix m.row m.col = (1 : Matrix α α ℚ) := by
      ext i j
      rw [Matrix.one_apply]
      exact m.entry i j
    have h := ATG.Lift.Shared.subrank M m.row m.col
    rwa [idt,Matrix.rank_one] at h

theorem cutRank_target [Fintype I] [DecidableEq I] (S : I → Finset ι) (t : I → ℕ) :
    cutRank L (target S t) = 2 ^ (∑ i, if Cross L (S i) then t i else 0) := by
  obtain ⟨α,_,_,card,⟨m⟩,⟨b⟩⟩ := label_blocks L S t
  exact (cutRank_blocks L m b).trans card

theorem cutRank_supply [Fintype I] (hc : Cross L univ) (S : I → Finset ι)
    (x : I → ℕ) (k : ℕ) :
    cutRank L (supply S x k) = 2^k * ∑ i, 2^(if Cross L (S i) then x i else 0) := by
  obtain ⟨α,_,_,card,⟨m⟩,⟨b⟩⟩ := supply_blocks S L hc x k
  exact (cutRank_blocks L m b).trans card

theorem cutRank_diag_pow (s : Finset ι) (n : ℕ) :
    cutRank L (diag s n) = 2 ^ (if Cross L s then n else 0) := by
  let S (_ : Unit) := s
  let t (_ : Unit) := n
  let e : Key (diag s n).axis ≃ Key (target S t).axis :=
    { toFun := fun z i _ => z i
      invFun := fun z i => z i ()
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have same : cutRank L (diag s n) = cutRank L (target S t) := by
    unfold cutRank
    rw [← Matrix.rank_submatrix _ e e]
    congr 1
    ext x y
    change (diag s n).entries (mix L x y) =
      if Agree S (fun _ => 2^n) (mix L (e x) (e y)) then 1 else 0
    rw [diag_entry]
    unfold Agree
    simp only [S,e,Equiv.coe_fn_mk,mix,ite_apply,forall_const]
    split <;> simp_all only [if_pos,if_neg]
  rw [same,cutRank_target,Fintype.sum_unique]

theorem cutRank_diag (s : Finset ι) :
    cutRank L (diag s 1) = if Cross L s then 2 else 1 := by
  rw [cutRank_diag_pow]
  split <;> simp

#print axioms cutRank_blocks
#print axioms cutRank_target
#print axioms cutRank_supply
#print axioms cutRank_diag_pow
#print axioms cutRank_diag
end ATG.Geo
