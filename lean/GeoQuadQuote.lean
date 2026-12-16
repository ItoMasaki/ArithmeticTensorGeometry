import GeoQuadTree
import GeoQuadProfile
import GeoFourApprox

/-! Compare demand on one dominated tree with the original supply.
The tree and the original cut measure have exactly the same scale. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

variable {I A : Type} [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A]
    {S : I → Finset (Fin 4)} {T : A → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ} {P Q : Cuts (Fin 4)}

theorem four_dominated_quote (one : Q.OneBalanced) (dom : ∀ s, width Q.w s ≤ width P.w s)
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width Q.w (T a) ≤ P.quoteSupply S x k :=
  (four_quote Q one rel).trans (four_quote_dominates P _ dom (width_nonneg Q.w Q.nn univ)
    (fun h => Cuts.width_of_zero_total (P := Q) h))

theorem four_tree_quote (P : Cuts (Fin 4)) (rel : target T t ≤ supply S x k) :
    ∃ Q : Cuts (Fin 4), Q.OneBalanced ∧ width Q.w univ = width P.w univ ∧
      (∀ s, width Q.w s ≤ width P.w s) ∧
      ∑ a, (t a : ℝ) * width Q.w (T a) ≤ P.quoteSupply S x k := by
  obtain ⟨_,_,_,_,_,_,_,_,h0,h1,h2,h3,hc,hb,ha,H⟩ := sorted_profile P
  obtain ⟨Q,one,total,dom,_⟩ := profile_tree H h0 h1 h2 h3 hc hb ha
  exact ⟨Q,one,total,dom,four_dominated_quote one dom rel⟩

/-- The placement-dependent factor applies to arbitrary demand and
supply menus, including active two-site labels on both sides. -/
theorem four_profile_quote {e : Equiv.Perm (Fin 4)} {s0 s1 s2 s3 a b c : ℝ}
    (H : Profile P e s0 s1 s2 s3 a b c)
    (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3)
    (hc : 0 ≤ c) (hb : c ≤ b) (ha : b ≤ a) (rel : target T t ≤ supply S x k) :
    ∑ i, (t i : ℝ) * width P.w (T i) ≤
      quadFactor b c (width P.w {e 0,e 3} + width P.w {e 1,e 2}) * P.quoteSupply S x k := by
  obtain ⟨Q,one,_,dom,lower⟩ := profile_tree H h0 h1 h2 h3 hc hb ha
  apply (inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (quadFactor_one hc hb _))).mp
  rw [mul_sum]
  refine (sum_le_sum ?_).trans (four_dominated_quote one dom rel)
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (lower _) (Nat.cast_nonneg _)

#print axioms four_dominated_quote
#print axioms four_tree_quote
#print axioms four_profile_quote
end ATG.Geo
