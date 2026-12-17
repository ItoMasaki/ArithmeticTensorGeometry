import GeoGaussWidth
import GeoGaussExample

/-! All support prices and the geometric target question can be stated
using the six distances alone. Neither a Gram factor nor integration is
needed in the resulting condition. -/
noncomputable section
namespace ATG.Geo
open Finset ATG.Precision ATG.ModOrder

/-- On two or three sites the ordered distance sum counts every edge
twice. On at most one site the value is zero. -/
def gramPrice (D : Fin 4 → Fin 4 → ℝ) (s : Finset (Fin 4)) : ℝ :=
  if s = univ then gramWidth D else
    (∑ i ∈ s, ∑ j ∈ s, D i j) / (2 * ((s.card - 1 : ℕ) : ℝ))

theorem gram_price_eq (P : Cuts (Fin 4)) (full : GramFull P) (s : Finset (Fin 4)) :
    width P.w s = gramPrice (cutDistance P) s := by
  unfold gramPrice
  split
  · subst s
    exact ((gram_full_width_iff P).mp full).2
  rename_i proper
  have lt := s.card_lt_iff_ne_univ.mpr proper
  rw [Fintype.card_fin] at lt
  have data := cutDistance_data P
  have size : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases size with h | h | h | h
  · simp [card_eq_zero.mp h]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp
  · rw [h]
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp h
    change cutDistance P i j = _
    simp [ij,data.diag,data.symm j i]
  rw [h]
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp h
  have tri : 2 * width P.w {i,j,k} =
      cutDistance P i j + cutDistance P j k + cutDistance P k i := width_triple _ _ _ _
  simp [ij,ik,jk,data.diag,data.symm j i,data.symm k j,data.symm i k]
  linarith only [tri]

theorem hilbert_price_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin 4 → E) (s : Finset (Fin 4)) (hs : s.Nonempty) :
    hilbertWidth s hs p = gramPrice (fun i j => dist (p i) (p j)) s := by
  obtain ⟨P,w,pairs⟩ := hilbert_cuts p
  have d : cutDistance P = fun i j => dist (p i) (p j) := funext fun i => funext (pairs i)
  rw [← w,← d]
  exact gram_price_eq P (gram_full_of_hilbert P p w) s

theorem gram_distance_target_iff {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (S : I → Finset (Fin 4)) :
    (∀ P : Cuts (Fin 4), GramFull P → P.TargetTest S) ↔
    ∀ D, DistanceData D → (distanceGram D).PosSemidef →
      ∀ t x k, target S t ≤ supply S x k →
      ∑ i, (t i : ℝ) * gramPrice D (S i) ≤
        sumPrice (fun i => gramPrice D (S i)) x (gramWidth D) + (k : ℝ) * gramWidth D := by
  constructor
  · intro test D data psd t x k rel
    obtain ⟨_,⟨P,rfl,_,full⟩,_⟩ := unique_geometric_width ((realizable_iff_gram data).mpr psd)
    have le := test P full t x k rel
    unfold Cuts.quoteSupply at le
    simpa only [((gram_full_width_iff P).mp full).2,gram_price_eq P full,gramPrice,
      if_true] using le
  intro test P full t x k rel
  have h := (gram_full_width_iff P).mp full
  unfold Cuts.quoteSupply
  simp only [h.2,gram_price_eq P full]
  exact test _ (cutDistance_data P) ((cut_gram_iff P).mpr h.1) t x k rel

theorem unit_gram_full_iff (P : Cuts (Fin 4)) (one : ∀ i j, i ≠ j → cutDistance P i j = 1) :
    GramFull P ↔ width P.w univ = 3 * Real.arccos (-(1/3)) / Real.pi := by
  have h : strictTriples (cutDistance P) := by
    intro i j k ij ik jk
    rw [one i j ij,one i k ik,one k j jk.symm]
    norm_num
  rw [gram_full_width_iff,equidistant_gram_det (cutDistance_data P).diag one,gramWidth,
    if_pos h,unit_edge_width one,and_iff_right (by norm_num)]

theorem equidistant_gram_full_iff (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1/2) :
    GramFull (equidistantCuts t lo hi) ↔ t = 3 * Real.arccos (-(1/3)) / Real.pi - 3/2 := by
  obtain ⟨w,one⟩ := equidistant_widths t lo hi
  rw [unit_gram_full_iff _ one,w,add_comm,← eq_sub_iff_add_eq]

#print axioms gram_price_eq
#print axioms hilbert_price_gram
#print axioms gram_distance_target_iff
#print axioms unit_gram_full_iff
#print axioms equidistant_gram_full_iff
end ATG.Geo
