import GeoRmsPrice
import GeoRmsRhombus

/-! Equality in the side estimate. The half-diagonals of a rhombus
are proportional to the diagonal demands. Zero demand uses any
nontrivial rhombus. -/
noncomputable section
namespace ATG.Geo
open Finset Real

private theorem balanced_sides (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ P : Cuts (Fin 4), GramFull P ∧ 0 < width P.w univ ∧
      (∀ i, normalizedSides P i = 1/2) ∧
      diagonalCost P a b = width P.w univ * sqrt (a^2+b^2) := by
  have make (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (pos : 0 < sqrt (u^2+v^2))
      (eq : a*u + b*v = sqrt (u^2+v^2) * sqrt (a^2+b^2)) :
      ∃ P : Cuts (Fin 4), GramFull P ∧ 0 < width P.w univ ∧
        (∀ i, normalizedSides P i = 1/2) ∧
        diagonalCost P a b = width P.w univ * sqrt (a^2+b^2) := by
    obtain ⟨P,full,w,s,t,l,r,x,y⟩ := rms_rhombus u v hu hv
    have hp : 0 < width P.w univ := by rw [w]; positivity
    refine ⟨P,full,hp,?_,?_⟩
    · intro i
      rw [normalizedSides,div_eq_iff hp.ne',w,s,t,l,r]
      fin_cases i <;> simp [Matrix.cons_val]
    rw [diagonalCost,x,y,w,mul_assoc,← eq]
    ring
  rcases (sqrt_nonneg (a^2+b^2)).eq_or_lt with z | h
  · have sa : a^2+b^2 = 0 := by rw [← sq_sqrt (by positivity : 0 ≤ a^2+b^2),← z]; norm_num
    exact make 1 0 (by norm_num) le_rfl (by norm_num) (by rw [← z]; nlinarith [sq_nonneg b])
  exact make a b ha hb h (by rw [Real.mul_self_sqrt (by positivity)]; ring)

theorem side_margin_attained (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (d k : ℕ) :
    ∃ P : Cuts (Fin 4), GramFull P ∧ 0 < width P.w univ ∧
      P.quoteSupply Clifford.S (sideBits d) k - diagonalCost P a b =
        width P.w univ * sideMargin a b d k := by
  obtain ⟨P,full,pos,eq,demand⟩ := balanced_sides a b ha hb
  refine ⟨P,full,pos,?_⟩
  rw [side_quote P pos,demand,sideMargin,mul_sub]
  simp only [eq,mul_one_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

/-- The exact best margin over every Euclidean four-site placement.
The slope hypothesis compares the Gibbs mass on the four sides with
twice the norm of the two demands. -/
theorem side_margin_iff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (d k : ℕ) (hd : 8 ≤ d) (slope : sideSlope a b d) (m : ℝ) :
    (∀ P : Cuts (Fin 4), GramFull P → width P.w univ * m ≤
      P.quoteSupply Clifford.S (sideBits d) k - diagonalCost P a b) ↔ m ≤ sideMargin a b d k := by
  constructor
  · intro bound
    obtain ⟨P,full,pos,eq⟩ := side_margin_attained a b ha hb d k
    exact le_of_mul_le_mul_left ((bound P full).trans_eq eq) pos
  intro h P full
  exact (mul_le_mul_of_nonneg_left h (width_nonneg P.w P.nn _)).trans
    (side_margin_bound P full a b d k hd slope)

#print axioms side_margin_attained
#print axioms side_margin_iff
end ATG.Geo
