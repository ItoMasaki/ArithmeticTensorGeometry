import GeoRegionBias

/-! Two distributions suffice for the six ordered regions of the
Clifford comparison. The surplus reserves four bits per unit width. -/
noncomputable section
namespace ATG.Geo.Clifford
open ATG.Partition Finset

private theorem bias_values (w : ℝ) :
    let r := fun j => rowSurplus (cutPayoff cuts S t S x 1) (sideBias w) j - 4
    let h := entropyBits (sideBias w)
    r cut0 = h + 505 ∧ r cut1 = h + 2 ∧ r cut2 = h + 505 ∧ r cut3 = h + 2 ∧
    r cut01 = h + 510 - 2068*w ∧ r cut02 = h + 1031 ∧ r cut03 = h - 524 + 2068*w := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [rowSurplus,cutPayoff,Cross,cut0,cut1,cut2,cut3,cut01,cut02,cut03,
      S,x,t,sideBias,Fin.sum_univ_succ,Matrix.cons_val] <;> ring

/-- Give the sides crossing the selected direction slightly more
probability, unless that direction already sees every side. -/
theorem biased_rows (z : Fin 3) (right : Bool) :
    ∃ p ∈ stdSimplex ℝ (Fin 6),
      let r := fun j => rowSurplus (cutPayoff cuts S t S x 1) p j - 4
      (37/10 ≤ r cut0 ∧ 37/10 ≤ r cut1 ∧ 37/10 ≤ r cut2 ∧ 37/10 ≤ r cut3) ∧
      (4 * (37/10) ≤ r cut01 + r cut02 + r cut03) ∧
      (0 ≤ r (if right then (orderCuts z).2.1 else (orderCuts z).1)) ∧
      (0 ≤ (1/2)*(r (orderCuts z).1 + r (orderCuts z).2.1) + (7/5)*(37/10)) := by
  let w : ℝ := if (if right then (orderCuts z).2.1 else (orderCuts z).1) = cut03
    then 61/240 else 59/240
  have ends : w = 59/240 ∨ w = 61/240 := by unfold w; split_ifs <;> simp
  obtain ⟨hp,h⟩ := side_bias_entropy ends
  obtain ⟨a,b,c,d,e,f,g⟩ := bias_values w
  dsimp only at a b c d e f g
  refine ⟨sideBias w,hp,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · dsimp only; linarith only [h,a]
  · dsimp only; linarith only [h,b]
  · dsimp only; linarith only [h,c]
  · dsimp only; linarith only [h,d]
  · dsimp only; linarith only [h,e,f,g]
  · fin_cases z <;> cases right <;>
      simp +decide [w,orderCuts,Matrix.cons_val] at h e f g ⊢ <;> linarith only [h,e,f,g]
  · fin_cases z <;> simp [orderCuts,Matrix.cons_val] <;>
      rcases ends with hw|hw <;> linarith only [hw,h,e,f,g]

#print axioms biased_rows
end ATG.Geo.Clifford
