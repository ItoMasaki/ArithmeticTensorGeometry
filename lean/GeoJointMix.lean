import GeoJointEntropy
import GeoJointPayoff

/-! Mixing supply distributions adds the same entropy gain to the
average surplus of every cut. A deficit on one cut can be offset by
this gain even when individual distributions fail to cover all cuts. -/
noncomputable section
namespace ATG.Geo
open Finset

variable {I J K : Type} [Fintype I] [Fintype K]

/-- Entropy gain in bits of a mixture over the mean component entropy. -/
def mixGain (w : K → ℝ) (p : K → I → ℝ) : ℝ :=
  entropyBits (fun i => ∑ k, w k * p k i) - ∑ k, w k * entropyBits (p k)

variable {w : K → ℝ} {p : K → I → ℝ}

theorem mixGain_nonneg (hw : w ∈ stdSimplex ℝ K) (hp : ∀ k, p k ∈ stdSimplex ℝ I) :
    0 ≤ mixGain w p :=
  sub_nonneg.mpr (entropyBits_mix hw hp)

theorem rowSurplus_mix (A : J → I → ℝ) (w : K → ℝ) (p : K → I → ℝ) (j : J) :
    rowSurplus A (fun i => ∑ k, w k * p k i) j =
      (∑ k, w k * rowSurplus A (p k) j) + mixGain w p := by
  unfold rowSurplus mixGain
  simp only [mul_add,sum_add_distrib,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (s := univ) (t := univ) (f := fun i k => w k * (p k i * A j i))]
  ring

/-- A necessary and sufficient condition for the specified mixture to
serve every row. The same entropy gain is available on each row. -/
theorem joint_mix_cover_iff (A : J → I → ℝ) (hw : w ∈ stdSimplex ℝ K)
    (hp : ∀ k, p k ∈ stdSimplex ℝ I) :
    JointCover A (fun i => ∑ k, w k * p k i) ↔
      ∀ j, -(∑ k, w k * rowSurplus A (p k) j) ≤ mixGain w p := by
  rw [JointCover,and_iff_right (simplex_mix hw hp)]
  exact forall_congr' fun j => by rw [rowSurplus_mix,neg_le_iff_add_nonneg,add_comm]

theorem joint_mix_cover (A : J → I → ℝ) (hw : w ∈ stdSimplex ℝ K)
    (hp : ∀ k, p k ∈ stdSimplex ℝ I)
    (budget : ∀ j, -(∑ k, w k * rowSurplus A (p k) j) ≤ mixGain w p) :
    JointCover A (fun i => ∑ k, w k * p k i) :=
  (joint_mix_cover_iff A hw hp).mpr budget

/-- The average scores alone sometimes suffice. -/
theorem joint_mix_cover_of_nonneg (A : J → I → ℝ) (hw : w ∈ stdSimplex ℝ K)
    (hp : ∀ k, p k ∈ stdSimplex ℝ I)
    (budget : ∀ j, 0 ≤ ∑ k, w k * rowSurplus A (p k) j) :
    JointCover A (fun i => ∑ k, w k * p k i) :=
  joint_mix_cover A hw hp fun j => (neg_nonpos.mpr (budget j)).trans (mixGain_nonneg hw hp)

theorem joint_mix_of_covers (A : J → I → ℝ) (hw : w ∈ stdSimplex ℝ K)
    (covers : ∀ k, JointCover A (p k)) :
    JointCover A (fun i => ∑ k, w k * p k i) :=
  joint_mix_cover_of_nonneg A hw (fun k => (covers k).1)
    fun j => sum_nonneg fun k _ => mul_nonneg (hw.1 k) ((covers k).2 j)

#print axioms mixGain_nonneg
#print axioms rowSurplus_mix
#print axioms joint_mix_cover_iff
#print axioms joint_mix_cover
#print axioms joint_mix_cover_of_nonneg
#print axioms joint_mix_of_covers
end ATG.Geo
