import GeoJointWeighted
import GeoJointMix
import GeoJointFaces

/-! Combine the three distributions supplied by the modular comparison.
The four singleton constraints survive any convex mixture. Each remaining
deficit is charged only at the mass of its own balanced cut. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision ATG.Partition Finset

abbrev BalancedSide := ↥(cuts.filter fun L => L.card = 2)

variable {I B : Type} [Fintype I] [Fintype B]
    {A : ↥cuts → I → ℝ} {p : BalancedSide → I → ℝ} {w : BalancedSide → ℝ}

/-- Each distribution covers the singleton cuts and its own balanced cut. -/
def FaceSystem (A : ↥cuts → I → ℝ) (p : BalancedSide → I → ℝ) : Prop :=
  (∀ L, p L ∈ stdSimplex ℝ I) ∧
    ∀ L (j : ↥cuts), j.val.card = 1 ∨ j.val = L.val → 0 ≤ rowSurplus A (p L) j

variable {T : B → Finset (Fin 4)} {t : B → ℕ}
    {S : I → Finset (Fin 4)} {x : I → ℕ} {k : ℕ}

theorem four_faces_exist [Nonempty I] [DecidableEq B] (rel : target T t ≤ supply S x k) :
    ∃ p, FaceSystem (cutPayoff cuts T t S x k) p := by
  have one (L : BalancedSide) := by
    obtain ⟨mem,two⟩ := mem_filter.mp L.property
    have left := ((mem_cuts_iff _).mp mem).resolve_left (by omega)
    exact four_joint_face L.val two left.2 rel
  choose p hp rows using one
  exact ⟨p,hp,rows⟩

private theorem singletons (hw : w ∈ stdSimplex ℝ BalancedSide) (hp : FaceSystem A p)
    (j : ↥cuts) (one : j.val.card = 1) :
    -(∑ L, w L * rowSurplus A (p L) j) ≤ mixGain w p := by
  apply le_trans _ (mixGain_nonneg hw hp.1)
  exact neg_nonpos.mpr (sum_nonneg fun L _ => mul_nonneg (hw.1 L) (hp.2 L j (.inl one)))

/-- For the given mixture, only the three balanced rows need checking. -/
theorem four_mixture_iff (hw : w ∈ stdSimplex ℝ BalancedSide) (hp : FaceSystem A p) :
    JointCover A (fun i => ∑ L, w L * p L i) ↔
      ∀ j : ↥cuts, j.val.card = 2 → -(∑ L, w L * rowSurplus A (p L) j) ≤ mixGain w p := by
  rw [joint_mix_cover_iff A hw hp.1]
  refine ⟨fun h j _ => h j,fun h j => ?_⟩
  rcases (mem_cuts_iff _).mp j.property with one|⟨two,_⟩
  · exact singletons hw hp j one
  · exact h j two

variable [Nonempty I]

theorem four_mixture_quote (P : Cuts (Fin 4)) (hw : w ∈ stdSimplex ℝ BalancedSide)
    (hp : FaceSystem (cutPayoff cuts T t S x k) p)
    (budget : ∀ j : ↥cuts, j.val.card = 2 →
      -(∑ L, w L * rowSurplus (cutPayoff cuts T t S x k) (p L) j) ≤ mixGain w p) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k :=
  four_joint_iff.mpr ⟨_,(four_mixture_iff hw hp).mpr budget⟩ P

/-- When a mixture falls short, retain the positive part of the
deficit on each balanced cut, weighted by its actual mass. -/
theorem four_mixture_residual (P : Cuts (Fin 4)) (hw : w ∈ stdSimplex ℝ BalancedSide)
    (hp : FaceSystem (cutPayoff cuts T t S x k) p) :
    ∑ a, (t a : ℝ) * width P.w (T a) ≤ P.quoteSupply S x k +
      ∑ j : ↥cuts, if j.val.card = 2 then quadMass P j.val *
        max 0 (-(∑ L, w L * rowSurplus (cutPayoff cuts T t S x k) (p L) j) - mixGain w p)
      else 0 := by
  let A := cutPayoff cuts T t S x k
  have bound := four_weighted_surplus (T := T) (t := t) (S := S) (x := x) (k := k)
    P (simplex_mix hw hp.1)
  rw [← sub_le_iff_le_add',← neg_sub]
  apply (neg_le_neg bound).trans
  rw [← sum_neg_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [rowSurplus_mix,← mul_neg,neg_add']
  by_cases two : j.val.card = 2
  · rw [if_pos two]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (quadMass_nonneg P _)
  · rw [if_neg two]
    have one := ((mem_cuts_iff _).mp j.property).resolve_right (fun h => two h.1)
    exact mul_nonpos_of_nonneg_of_nonpos (quadMass_nonneg P _)
      (sub_nonpos.mpr (singletons hw hp j one))

#print axioms four_faces_exist
#print axioms four_mixture_iff
#print axioms four_mixture_quote
#print axioms four_mixture_residual
end ATG.Geo
