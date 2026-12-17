import GeoAsymOptimal

/-! Nonuniform covers of the six positive faces, and the diagonal
instance of the geometric TargetTest for this menu. -/
noncomputable section
namespace ATG.Geo
open Finset

/-- Central inversion lets one keep just the face with coordinate +1
from each pair of opposite faces. -/
theorem frame_positive_face {x : Fin 6 → ℝ} (hx : FrameValid x) :
    ∃ y, FrameValid y ∧ (∃ i, y i = 1) ∧ frameDistance y = frameDistance x := by
  obtain ⟨i,hi⟩ := hx.2
  rcases (abs_eq zero_le_one).mp hi with h | h
  · exact ⟨x,hx,⟨i,h⟩,rfl⟩
  have valid : FrameValid (-x) :=
    ⟨fun j => by simpa using hx.1 j,i,by simpa using hi⟩
  have neg : gramFrame (-x) = -gramFrame x := by simpa using gramFrame_smul (-1) x
  have pair (j k : Fin 4) : dist (gramFrame (-x) j) (gramFrame (-x) k) =
      dist (gramFrame x j) (gramFrame x k) := by rw [neg,Pi.neg_apply,Pi.neg_apply,dist_neg_neg]
  have total : frameWidth (-x) = frameWidth x := meanWidth_congr _ _ _ _ pair
  refine ⟨-x,valid,⟨i,by simp [h]⟩,?_⟩
  funext j k
  rw [frameDistance,frameDistance,pair,total]

/-- Different cells may use different radii and different rounding errors.
Only the covering property and the local price inequalities are needed. -/
theorem asym_cover_lower {I : Type} (d : Fin 4 → ℕ) (k : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (m : ℝ) (center : I → Fin 6 → ℝ) (radius : I → ℝ)
    (cover : ∀ x, FrameValid x → (∃ j, x j = 1) →
      ∃ i, ∀ j, |x j - center i j| ≤ radius i)
    (valid : ∀ i, FrameValid (center i))
    (bound : ∀ i, m + 10 * asymScale d a b * radius i ≤ framePrice d k a b (center i)) :
    m ≤ asymOpt d k a b := by
  rw [← asym_bound_iff d k ha hb,asym_frame_iff]
  intro x hx
  obtain ⟨y,hy,face,h⟩ := frame_positive_face hx
  obtain ⟨i,hi⟩ := cover y hy face
  have le := (abs_le.mp (frame_price_stable d k ha hb hy (valid i)
    ((abs_nonneg _).trans (hi 0)) hi)).1
  rw [← h]
  change m ≤ framePrice d k a b y
  linarith only [le,bound i]

def diagonalBits (a b : ℕ) : Fin 6 → ℕ := ![0,0,0,0,a,b]

/-- Exact price criterion for a fixed menu. Whether the corresponding
modular comparison holds is a separate question. -/
theorem asym_target_iff (d : Fin 4 → ℕ) (k a b : ℕ) :
    (∀ P : Cuts (Fin 4), GramFull P →
      ∑ i, (diagonalBits a b i : ℝ) * width P.w (Clifford.S i) ≤
        P.quoteSupply Clifford.S (asymBits d) k) ↔ 0 ≤ asymOpt d k a b := by
  have eq (P : Cuts (Fin 4)) :
      (∑ i, (diagonalBits a b i : ℝ) * width P.w (Clifford.S i)) = diagonalCost P a b := by
    simp [Fin.sum_univ_succ,Clifford.S,diagonalBits,diagonalCost,cutDistance,Matrix.cons_val]
  rw [← asym_bound_iff d k (Nat.cast_nonneg a) (Nat.cast_nonneg b),AsymBound]
  simp only [eq,mul_zero,sub_nonneg]

#print axioms frame_positive_face
#print axioms asym_cover_lower
#print axioms asym_target_iff
end ATG.Geo
