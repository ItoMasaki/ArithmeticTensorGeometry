import ModularRank
import MatrixSpectrum

/-! A flattening sees every entry on the diagonal. If one side of
the cut is empty, the matrix factors through a single coordinate. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cutRank_zero_iff (L : Finset ι) (X : Based ι) :
    cutRank L X = 0 ↔ X.entries = 0 := by
  let M := Matrix.of fun x y : Key X.axis => X.entries (mix L x y)
  change M.rank = 0 ↔ _
  constructor
  · intro hz
    obtain ⟨A,B,eq⟩ := (MatrixSpectrum.restrict_iff (0 : Matrix Unit Unit ℚ) M).mpr
      (by rw [hz,rank_zero])
    have zero : M = 0 := by rw [← eq,Matrix.mul_zero,Matrix.zero_mul]
    funext x
    have mix_self : mix L x x = x := by funext i; simp [mix]
    simpa only [M,Matrix.of_apply,mix_self] using congrFun (congrFun zero x) x
  · intro hz
    have zero : M = 0 := Matrix.ext fun x y => congrFun hz (mix L x y)
    rw [zero,rank_zero]

theorem cutRank_constant (L : Finset ι) (h : ¬ Cross L univ) (X : Based ι)
    (hx : X.entries ≠ 0) : cutRank L X = 1 := by
  apply le_antisymm _ (Nat.pos_of_ne_zero (mt (cutRank_zero_iff L X).mp hx))
  let M := Matrix.of fun x y : Key X.axis => X.entries (mix L x y)
  let A := Matrix.of fun x : Key X.axis => fun _ : Unit => if L = ∅ then 1 else X.entries x
  let B := Matrix.of fun _ : Unit => fun y : Key X.axis => if L = ∅ then X.entries y else 1
  have factor : M = A * B := by
    ext x y
    simp only [M,A,B,Matrix.mul_apply,Matrix.of_apply,Fintype.sum_unique]
    rcases L.eq_empty_or_nonempty with zero | ⟨a,ha⟩
    · rw [if_pos zero,if_pos zero,one_mul]
      exact congrArg X.entries (funext fun i => by simp [zero,mix])
    have all : ∀ i, i ∈ L :=
      fun i => by_contra fun hi => h ⟨⟨a,mem_univ _,ha⟩,i,mem_univ _,hi⟩
    have ne : L ≠ ∅ := Finset.Nonempty.ne_empty ⟨a,ha⟩
    rw [if_neg ne,if_neg ne,mul_one]
    exact congrArg X.entries (funext fun i => by simp [all,mix])
  change M.rank ≤ 1
  rw [factor]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq Fintype.card_unit)

#print axioms cutRank_zero_iff
#print axioms cutRank_constant
end ATG.Geo
