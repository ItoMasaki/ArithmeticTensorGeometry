import GeoJointWeighted

/-! Canonical four-site directions and the three cyclic orders of
the balanced cuts. The last cut can always be chosen lightest. -/
namespace ATG.Geo
open ATG.Partition Finset

def cut0 : ↥cuts := ⟨{0}, by decide⟩
def cut1 : ↥cuts := ⟨{1}, by decide⟩
def cut2 : ↥cuts := ⟨{2}, by decide⟩
def cut3 : ↥cuts := ⟨{3}, by decide⟩
def cut01 : ↥cuts := ⟨{0,1}, by decide⟩
def cut02 : ↥cuts := ⟨{0,2}, by decide⟩
def cut03 : ↥cuts := ⟨{0,3}, by decide⟩

theorem seven_sum (f : ↥cuts → ℝ) :
    ∑ j, f j = f cut0 + f cut1 + f cut2 + f cut3 + f cut01 + f cut02 + f cut03 := by
  rw [show (univ : Finset (↥cuts)) = {cut0,cut1,cut2,cut3,cut01,cut02,cut03} by decide]
  simp +decide [add_assoc]

/-- The balanced cuts in cyclic order, with the lightest candidate last. -/
def orderCuts : Fin 3 → ↥cuts × ↥cuts × ↥cuts :=
  ![(cut01,cut02,cut03), (cut02,cut03,cut01), (cut03,cut01,cut02)]

def regionPerm : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.refl _, (Equiv.swap 2 3).trans (Equiv.swap 1 2),
    (Equiv.swap 1 2).trans (Equiv.swap 2 3)]

theorem region_order (z : Fin 3) :
    (orderCuts z).1.val = {regionPerm z 0,regionPerm z 1} ∧
    (orderCuts z).2.1.val = {regionPerm z 0,regionPerm z 2} ∧
    (orderCuts z).2.2.val = {regionPerm z 0,regionPerm z 3} := by
  revert z
  decide

theorem lightest_cut (f : ↥cuts → ℝ) :
    ∃ z, f (orderCuts z).2.2 ≤ f (orderCuts z).1 ∧ f (orderCuts z).2.2 ≤ f (orderCuts z).2.1 := by
  rcases le_total (f cut01) (f cut02) with a|a
  · rcases le_total (f cut01) (f cut03) with b|b
    · exact ⟨1,a,b⟩
    · exact ⟨0,b,b.trans a⟩
  · rcases le_total (f cut02) (f cut03) with b|b
    · exact ⟨2,b,a⟩
    · exact ⟨0,b.trans a,b⟩

theorem region_sum (f : ↥cuts → ℝ) (z : Fin 3) :
    f cut01 + f cut02 + f cut03 =
      f (orderCuts z).1 + f (orderCuts z).2.1 + f (orderCuts z).2.2 := by
  fin_cases z <;> simp [orderCuts,Matrix.cons_val,add_comm,add_left_comm,add_assoc]

#print axioms seven_sum
#print axioms region_order
#print axioms lightest_cut
#print axioms region_sum
end ATG.Geo
