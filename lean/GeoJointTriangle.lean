import GeoQuadProfile
import GeoQuadBuild
import GeoFourTarget

/-! Fold two balanced cuts into singleton cuts while keeping all widths
on one triangle, the opposite triple and the full support. This works
for arbitrary cut measures, independently of any Euclidean realization. -/
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

/-- All subsets of the first triangle, the other triple through its
edge 12, the full support and all supports of size at most one. -/
def TriangleMenu (e : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)) : Prop :=
  s ⊆ {e 0,e 1,e 2} ∨ s = {e 1,e 2,e 3} ∨ s = univ ∨ s.card ≤ 1

private theorem triangle_cases {e : Equiv.Perm (Fin 4)} {s : Finset (Fin 4)}
    (hs : TriangleMenu e s) :
    s = univ ∨ s = {e 1,e 2,e 3} ∨ s = {e 0,e 1,e 2} ∨
      s = {e 0,e 1} ∨ s = {e 0,e 2} ∨ s = {e 1,e 2} ∨ s.card ≤ 1 := by
  rcases hs with sub|rfl|rfl|small
  · have bound : ({e 0,e 1,e 2} : Finset (Fin 4)).card = 3 := by simp +decide
    have sz := card_le_card sub
    by_cases small : s.card ≤ 1
    · simp [small]
    by_cases two : s.card = 2
    · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp two
      simp only [insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton] at sub
      obtain ⟨hi,hj⟩ := sub
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> simp [pair_comm]
    exact .inr (.inr (.inl (eq_of_subset_of_card_le sub (by omega))))
  · exact .inr (.inl rfl)
  · exact .inl rfl
  simp [small]

/-- Move the masses of 01|23 and 02|13 to sites 2 and 1 respectively.
The last two edges of triangle 123 may change but their sum is fixed. -/
theorem triangle_menu_tree (P : Cuts (Fin 4)) (e : Equiv.Perm (Fin 4)) :
    ∃ Q : Cuts (Fin 4), Q.OneBalanced ∧
      ∀ s, TriangleMenu e s → width Q.w s = width P.w s := by
  have H := quad_profile P e
  obtain ⟨Q,one,G⟩ := build_profile ((Equiv.swap 1 3).trans e)
    (quadMass_nonneg P {e 0}) (quadMass_nonneg P {e 3})
    (add_nonneg (quadMass_nonneg P {e 2}) (quadMass_nonneg P {e 0,e 1}))
    (add_nonneg (quadMass_nonneg P {e 1}) (quadMass_nonneg P {e 0,e 2}))
    (quadMass_nonneg P {e 0,e 3})
  obtain ⟨total,_,d21,d02,d31,d01,d32⟩ := G
  simp +decide only [Equiv.trans_apply,Equiv.swap_apply_def,if_false,if_true]
    at d21 d02 d31 d01 d32
  rw [pair_comm (e 2) (e 1)] at d21
  rw [pair_comm (e 3) (e 1)] at d31
  rw [pair_comm (e 3) (e 2)] at d32
  refine ⟨Q,one,fun s hs => ?_⟩
  rcases triangle_cases hs with rfl|rfl|rfl|rfl|rfl|rfl|small
  · linarith only [H.total,total]
  · have q := width_triple Q.w (e 1) (e 2) (e 3)
    have p := width_triple P.w (e 1) (e 2) (e 3)
    rw [pair_comm (e 3) (e 1)] at q p
    linarith only [q,p,d21,d31,d32,H.d12,H.d13,H.d23]
  · have q := width_triple Q.w (e 0) (e 1) (e 2)
    have p := width_triple P.w (e 0) (e 1) (e 2)
    rw [pair_comm (e 2) (e 0)] at q p
    linarith only [q,p,d01,d02,d21,H.d01,H.d02,H.d12]
  · linarith only [d01,H.d01]
  · linarith only [d02,H.d02]
  · linarith only [d21,H.d12]
  rcases Nat.eq_zero_or_pos s.card with h|h
  · simp [card_eq_zero.mp h]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm small h)
  simp

variable {I A : Type} [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A]
    {S : I → Finset (Fin 4)} {T : A → Finset (Fin 4)}
    {t : A → ℕ} {x : I → ℕ} {k : ℕ}

theorem four_triangle_menu_quote (P : Cuts (Fin 4)) (e : Equiv.Perm (Fin 4))
    (ht : ∀ a, TriangleMenu e (T a)) (hs : ∀ i, TriangleMenu e (S i))
    (rel : target T t ≤ supply S x k) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k := by
  obtain ⟨Q,one,w⟩ := triangle_menu_tree P e
  have full : TriangleMenu e univ := .inr (.inr (.inl rfl))
  simpa only [Cuts.quoteSupply,fun a => w _ (ht a),fun i => w _ (hs i),w _ full] using
    four_quote Q one rel

theorem four_triangle_menu_target [DecidableEq I] (P : Cuts (Fin 4))
    (e : Equiv.Perm (Fin 4)) (S : I → Finset (Fin 4))
    (hs : ∀ i, TriangleMenu e (S i)) : P.TargetTest S :=
  fun _ _ _ rel => four_triangle_menu_quote P e hs hs rel

#print axioms triangle_menu_tree
#print axioms four_triangle_menu_quote
#print axioms four_triangle_menu_target
end ATG.Geo
