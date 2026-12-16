import GeoQuadProfile
import GeoQuadBuild
import GeoQuadSupport

/-! If the perimeter is twice the full width, one can preserve all pairs
except a chosen diagonal. The exact loss on that diagonal is the excess
in the four-point inequality. -/
noncomputable section
namespace ATG.Geo
open Finset

def diagonalGap (P : Cuts (Fin 4)) : ℝ :=
  width P.w {0,2} + width P.w {1,3} -
    max (width P.w {0,1} + width P.w {2,3}) (width P.w {0,3} + width P.w {1,2})

/-- Put the chosen diagonal first, then place the lighter pair of
opposite sides at 01 and 23. -/
private theorem diagonal_order (P : Cuts (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
    (D : Finset (Fin 4)) (diag : D = {0,2} ∨ D = {1,3}) :
    ∃ e : Equiv.Perm (Fin 4), D = {e 0,e 2} ∧
      width P.w {e 0,e 1} + width P.w {e 2,e 3} ≤
        width P.w {e 0,e 3} + width P.w {e 1,e 2} ∧
      2 * width P.w univ = width P.w {e 0,e 1} + width P.w {e 2,e 3} +
        width P.w {e 0,e 3} + width P.w {e 1,e 2} ∧
      diagonalGap P = width P.w {e 0,e 2} + width P.w {e 1,e 3} -
        (width P.w {e 0,e 3} + width P.w {e 1,e 2}) := by
  let f : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  rcases diag with rfl|rfl <;> rcases le_total
    (width P.w {0,1} + width P.w {2,3}) (width P.w {0,3} + width P.w {1,2}) with h|h
  case' inl.inl => refine ⟨Equiv.refl _,rfl,?_,?_,?_⟩
  case' inl.inr => refine ⟨Equiv.swap 1 3,rfl,?_,?_,?_⟩
  case' inr.inl => refine ⟨f,rfl,?_,?_,?_⟩
  case' inr.inr => refine ⟨(Equiv.swap 1 3).trans f,rfl,?_,?_,?_⟩
  all_goals
    simp +decide [f,Equiv.swap_apply_def,diagonalGap,pair_comm] at *
    linarith [max_eq_left h,max_eq_right h]

/-- Concentrate the entire loss on either specified diagonal. Transfer
the lighter balanced mass to both endpoints of the other diagonal. -/
theorem diagonal_tree (P : Cuts (Fin 4))
    (tight : 2 * width P.w univ =
      width P.w {0,1} + width P.w {1,2} + width P.w {2,3} + width P.w {3,0})
    (D : Finset (Fin 4)) (diag : D = {0,2} ∨ D = {1,3}) :
    ∃ Q : Cuts (Fin 4), Q.OneBalanced ∧ width Q.w univ = width P.w univ ∧
      (∀ s, width Q.w s ≤ width P.w s) ∧
      ∀ i j : Fin 4, width P.w {i,j} - width Q.w {i,j} =
        if ({i,j} : Finset (Fin 4)) = D then diagonalGap P else 0 := by
  obtain ⟨e,rfl,order,perim,gap⟩ := diagonal_order P tight D diag
  have H := quad_profile P e
  have zero : quadMass P {e 0,e 2} = 0 := by
    linarith only [perim,H.total,H.d01,H.d23,H.d03,H.d12]
  have trim : 0 ≤ quadMass P {e 0,e 1} - quadMass P {e 0,e 3} := by
    linarith only [order,H.d01,H.d23,H.d03,H.d12]
  have loss : diagonalGap P = 2 * quadMass P {e 0,e 3} := by
    linarith only [gap,zero,H.d02,H.d13,H.d03,H.d12]
  have hc := quadMass_nonneg P {e 0,e 3}
  obtain ⟨Q,one,G⟩ := build_profile e (quadMass_nonneg P {e 0})
    (add_nonneg (quadMass_nonneg P {e 1}) hc) (quadMass_nonneg P {e 2})
    (add_nonneg (quadMass_nonneg P {e 3}) hc) trim
  have total : width Q.w univ = width P.w univ := by linarith only [G.total,H.total,zero]
  have h01 : width P.w {e 0,e 1} - width Q.w {e 0,e 1} = 0 :=
    by linarith only [G.d01,H.d01,zero]
  have h23 : width P.w {e 2,e 3} - width Q.w {e 2,e 3} = 0 :=
    by linarith only [G.d23,H.d23,zero]
  have h02 : width P.w {e 0,e 2} - width Q.w {e 0,e 2} = diagonalGap P :=
    by linarith only [G.d02,H.d02,loss]
  have h13 : width P.w {e 1,e 3} - width Q.w {e 1,e 3} = 0 :=
    by linarith only [G.d13,H.d13]
  have h03 : width P.w {e 0,e 3} - width Q.w {e 0,e 3} = 0 :=
    by linarith only [G.d03,H.d03,zero]
  have h12 : width P.w {e 1,e 2} - width Q.w {e 1,e 2} = 0 :=
    by linarith only [G.d12,H.d12,zero]
  refine ⟨Q,one,total,?_,?_⟩
  · have dom : ∀ s, 1 * width Q.w s ≤ width P.w s := by
      apply quad_width_le e <;>
        linarith only [total,h01,h23,h02,h13,h03,h12,loss,hc]
    simpa using dom
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  have same : ({e i,e j} : Finset (Fin 4)) = {e 0,e 2} ↔
      ({i,j} : Finset (Fin 4)) = {0,2} := by
    simpa using map_inj (f := e.toEmbedding) (s₁ := {i,j}) (s₂ := {0,2})
  simp only [same]
  fin_cases i <;> fin_cases j <;> simp +decide <;>
    first | assumption | rw [pair_comm]; assumption

#print axioms diagonal_tree
end ATG.Geo
