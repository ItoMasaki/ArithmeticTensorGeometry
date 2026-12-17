import ModularSpace
import ModularPointCut
import ModularRankZero

/-! A concrete modular spectral space, including placements with
repeated labels, arbitrary positive scale and zero tensors. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision ATG.ModOrder Finset
open scoped Classical

variable {E ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Regroups.rank_eq {p : ι → E} {q : κ → E} {X : Based ι} {Y : Based κ}
    (h : Regroups p q X Y) (U : Set E) : cutRank (side p U) X = cutRank (side q U) Y := by
  obtain ⟨e,coord,blocks⟩ := h
  unfold cutRank
  rw [← Matrix.rank_submatrix _ e e]
  congr 1
  ext x y
  exact (coord _).trans (congrArg Y.entries (blocks U x y))

namespace ModularSpace
variable [MetricSpace E] (a b : E) (ne : a ≠ b) (two : ∀ x, x = a ∨ x = b)
include ne two in
omit [DecidableEq ι] [MetricSpace E] in
private theorem separates (p : ι → E) (s : Finset ι) :
    Cross (side p {a}) s ↔ ∃ i ∈ s, ∃ j ∈ s, p i ≠ p j := by
  simp only [Cross,side,mem_filter,mem_univ,true_and,Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨i,hi,ea⟩,j,hj,nj⟩
    exact ⟨i,hi,j,hj,fun eq => nj (eq.symm.trans ea)⟩
  rintro ⟨i,hi,j,hj,h⟩
  rcases two (p i) with ei|ei <;> rcases two (p j) with ej|ej
  · exact (h (ei.trans ej.symm)).elim
  · exact ⟨⟨i,hi,ei⟩,j,hj,fun e => ne (e.symm.trans ej)⟩
  · exact ⟨⟨j,hj,ej⟩,i,hi,fun e => ne (e.symm.trans ei)⟩
  · exact (h (ei.trans ej.symm)).elim

/-- One formula for every list, with no restriction on how many
axes occupy either endpoint. -/
def twoPoint (a b : E) (ne : a ≠ b) (two : ∀ x, x = a ∨ x = b) : ModularSpace E where
  value p X := (cutRank (side p {a}) X : ℝ) ^ dist a b
  zero p X := by
    have pos := dist_pos.mpr ne
    rw [Real.rpow_eq_zero_iff_of_nonneg (Nat.cast_nonneg _),
      and_iff_left pos.ne',Nat.cast_eq_zero,cutRank_zero_iff]
  mono p _ _ h := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (cutRank_mono _ h)) dist_nonneg
  constant p hp X hx := by
    have h : ¬ Cross (side p {a}) univ := by
      rw [separates a b ne two]
      rintro ⟨i,_,j,_,bad⟩
      exact bad (hp i j)
    rw [cutRank_constant _ h X hx,Nat.cast_one,Real.one_rpow]
  chart p hp := by
    obtain ⟨i,j,hij⟩ := hp
    have h := (separates a b ne two p univ).mpr ⟨i,mem_univ _,j,mem_univ _,hij⟩
    exact ⟨cutPoint _ h,dist a b,dist_pos.mpr ne,fun _ => rfl⟩
  wire p i j := by
    rw [cutRank_diag]
    by_cases h : p i = p j
    · have no : ¬ Cross (side p {a}) {i,j} := by
        simp [Cross,side,h]
      rw [if_neg no,Nat.cast_one,Real.one_rpow,h,dist_self,Real.rpow_zero]
    have yes := (separates a b ne two p {i,j}).mpr ⟨i,by simp,j,by simp,h⟩
    have len : dist (p i) (p j) = dist a b := by
      rcases two (p i) with ei|ei <;> rcases two (p j) with ej|ej
      · exact (h (ei.trans ej.symm)).elim
      · rw [ei,ej]
      · rw [ei,ej,dist_comm]
      · exact (h (ei.trans ej.symm)).elim
    rw [if_pos yes,Nat.cast_ofNat,len]
  compatible p q X Y h := by rw [h.rank_eq {a}]

/-- The seed for geodesic extension, on the actual endpoints in ℝ. -/
def endpoints : ModularSpace (↥({0,1} : Set ℝ)) :=
  twoPoint ⟨0,by simp⟩ ⟨1,by simp⟩ (by simp) (by
    rintro ⟨x,hx⟩
    rcases Set.mem_insert_iff.mp hx with h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp h)))

#print axioms twoPoint
#print axioms endpoints
end ModularSpace
end ATG.Geo
