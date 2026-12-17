import GeoRegionData

/-! On one interval the two endpoint inequalities control all ratios.
The common part c of the three balanced weights can contribute 4*c
towards the mass required by the Euclidean product inequality. -/
namespace ATG.Geo
open ATG.Partition Finset

private theorem split_excess {a b c : ℝ} (ca : c ≤ a) (cb : c ≤ b) :
    ∃ m r : ℝ, 0 ≤ m ∧ 0 ≤ r ∧ r ≤ 1 ∧ a-c = m*(1-r) ∧ b-c = m*r := by
  have x := sub_nonneg.mpr ca
  have y := sub_nonneg.mpr cb
  let m := (a-c)+(b-c)
  rcases (show 0 ≤ m from add_nonneg x y).eq_or_lt with zero|pos
  · refine ⟨0,0,le_rfl,le_rfl,zero_le_one,?_,?_⟩ <;> unfold m at zero <;> linarith
  have eq := mul_div_cancel₀ (b-c) pos.ne'
  refine ⟨m,(b-c)/m,pos.le,div_nonneg y pos.le,(div_le_one pos).mpr
    (le_add_of_nonneg_left x),?_,eq.symm⟩
  rw [mul_sub,mul_one,eq]
  unfold m
  ring

private theorem chord_cost {s : RegionChord} {d u v t m X : ℝ}
    (hd : 0 ≤ d) (hm : 0 ≤ m) (hx : 0 ≤ X) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (prod : 8 * (m*(1-((1-t)*s.l+t*s.h))) * (m*((1-t)*s.l+t*s.h)) ≤ X^2)
    (lo : 0 ≤ (1-s.l)*u+s.l*v+s.L*d) (hi : 0 ≤ (1-s.h)*u+s.h*v+s.H*d) :
    0 ≤ X*d + m*(1-((1-t)*s.l+t*s.h))*u + m*((1-t)*s.l+t*s.h)*v := by
  have cost := region_mass s.left s.right s.left_sq s.right_sq ht ht' hm hx prod
  have avg := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') lo) (mul_nonneg ht hi)
  linarith only [mul_le_mul_of_nonneg_right cost hd,mul_nonneg hm avg]

variable {D : Type} {σ : D → RegionChord} (cover : CoversRatios σ)
include cover

/-- An actual profile selects an interval independently of the payoff
rows. The selected interval works for every certificate on that interval. -/
theorem region_select (f : ↥cuts → ℝ) (nn : ∀ j, 0 ≤ f j) (z : Fin 3)
    (ca : f (orderCuts z).2.2 ≤ f (orderCuts z).1)
    (cb : f (orderCuts z).2.2 ≤ f (orderCuts z).2.1)
    (prod : 8 * (f (orderCuts z).1 - f (orderCuts z).2.2) *
      (f (orderCuts z).2.1 - f (orderCuts z).2.2) ≤
      (f cut0 + f cut1 + f cut2 + f cut3 + 4*f (orderCuts z).2.2)^2) :
    ∃ i, ∀ r, RegionRows (σ i) z r → 0 ≤ ∑ j, f j * r j := by
  obtain ⟨m,x,hm,hx,hx',eq₁,eq₂⟩ := split_excess ca cb
  obtain ⟨i,low,high⟩ := cover x hx hx'
  obtain ⟨t,ht,ht',eq⟩ := region_interpolate low high
  subst x
  rw [eq₁,eq₂] at prod
  refine ⟨i,?_⟩
  rintro r ⟨d,hd,⟨h0,h1,h2,h3⟩,common,lo,hi⟩
  have nonneg := add_nonneg (add_nonneg (add_nonneg (add_nonneg (nn cut0) (nn cut1))
    (nn cut2)) (nn cut3)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (nn (orderCuts z).2.2))
  have cost := chord_cost (s := σ i) hd hm nonneg ht ht' prod lo hi
  rw [← eq₁,← eq₂] at cost
  rw [region_sum r z] at common
  rw [seven_sum,add_assoc _ _ (f cut03 * r cut03),add_assoc _ _ (f cut02 * r cut02 + _),
    ← add_assoc (f cut01 * r cut01),region_sum (fun j => f j * r j) z]
  linarith only [cost,mul_le_mul_of_nonneg_left common (nn (orderCuts z).2.2),
    mul_le_mul_of_nonneg_left h0 (nn cut0),mul_le_mul_of_nonneg_left h1 (nn cut1),
    mul_le_mul_of_nonneg_left h2 (nn cut2),mul_le_mul_of_nonneg_left h3 (nn cut3)]

#print axioms region_select
end ATG.Geo
