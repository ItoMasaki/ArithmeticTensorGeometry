import GeoQuadData
import GeoStar
import PartitionCuts
import Mathlib.Data.Fintype.Perm

/-! Fold complementary cuts, then sort the three balanced directions
by relabeling the sites. The order works for ties and vanishing masses. -/
noncomputable section
namespace ATG.Geo
open ATG.Partition Finset
open scoped Classical

variable (P : Cuts (Fin 4))

/-- The two orientations represent the same unordered partition. -/
def quadMass (L : Finset (Fin 4)) : ℝ := P.w L + P.w Lᶜ

theorem quadMass_nonneg (L : Finset (Fin 4)) : 0 ≤ quadMass P L :=
  add_nonneg (P.nn _) (P.nn _)

private theorem fold_cuts (F : Finset (Fin 4) → ℝ)
    (zero : ∀ L, ¬ Cross L univ → F L = 0) :
    ∑ L, F L = ∑ L ∈ cuts, (F L + F Lᶜ) := by
  let inv : Equiv.Perm (Finset (Fin 4)) :=
    ⟨HasCompl.compl,HasCompl.compl,compl_compl,compl_compl⟩
  let G (L : Finset (Fin 4)) := if Lᶜ ∈ cuts then F L else 0
  calc
    _ = ∑ L, ((if L ∈ cuts then F L else 0) + G L) := by
      refine sum_congr rfl fun L _ => ?_
      by_cases h : L ∈ cuts
      · simp [G,h,no_complement h]
      by_cases hc : Lᶜ ∈ cuts
      · simp [G,h,hc]
      have off : ¬ Cross L univ := mt (classify L).mp (not_or.mpr ⟨h,hc⟩)
      simp [G,zero L off]
    _ = _ := by
      rw [sum_add_distrib,← Equiv.sum_comp inv G,sum_add_distrib]
      simp only [inv,G,Equiv.coe_fn_mk,compl_compl,← sum_filter,filter_univ_mem]

private theorem cross_map (e : Equiv.Perm (Fin 4)) (L s : Finset (Fin 4)) :
    Cross (L.map e.toEmbedding) (s.map e.toEmbedding) ↔ Cross L s := by
  simp only [Cross,mem_map_equiv]
  apply and_congr <;> exact e.symm.exists_congr fun _ => Iff.rfl

/-- The seven unoriented cuts compute the width of every relabeled support. -/
theorem quad_width (e : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)) :
    width P.w (s.map e.toEmbedding) =
      ∑ L ∈ cuts, if Cross L s then quadMass P (L.map e.toEmbedding) else 0 := by
  let F (L : Finset (Fin 4)) := if Cross L s then P.w (L.map e.toEmbedding) else 0
  have zero (L) (h : ¬ Cross L univ) : F L = 0 := by
    apply if_neg
    rintro ⟨⟨i,_,hi⟩,j,_,hj⟩
    exact h ⟨⟨i,mem_univ _,hi⟩,j,mem_univ _,hj⟩
  calc
    _ = ∑ L, F L := by
      rw [width,← Equiv.sum_comp e.finsetCongr]
      simp only [Equiv.finsetCongr_apply,cross_map,F]
    _ = _ := by
      rw [fold_cuts F zero]
      refine sum_congr rfl fun L _ => ?_
      have comp : Lᶜ.map e.toEmbedding = (L.map e.toEmbedding)ᶜ := by
        ext i
        simp only [mem_map_equiv,mem_compl]
      simp only [F,cross_compl,comp,quadMass]
      split <;> simp

/-- All seven coordinates of a profile are cut masses in the given order. -/
theorem quad_profile (e : Equiv.Perm (Fin 4)) :
    Profile P e (quadMass P {e 0}) (quadMass P {e 1}) (quadMass P {e 2}) (quadMass P {e 3})
      (quadMass P {e 0,e 1}) (quadMass P {e 0,e 2}) (quadMass P {e 0,e 3}) := by
  have pair (i j : Fin 4) : ({i,j} : Finset (Fin 4)).map e.toEmbedding = {e i,e j} :=
    by simp
  constructor
  · simpa +decide [map_univ_equiv,cuts,Cross,add_assoc] using quad_width P e univ
  all_goals
    rw [← pair,quad_width]
    simp +decide [cuts,Cross,add_assoc]

/-- Maximize the difference between the first and last balanced masses.
Each adjacent swap can only decrease that difference. -/
private theorem order_masses :
    ∃ e : Equiv.Perm (Fin 4), e 0 = 0 ∧
      quadMass P {e 0,e 3} ≤ quadMass P {e 0,e 2} ∧
      quadMass P {e 0,e 2} ≤ quadMass P {e 0,e 1} := by
  let keep := univ.filter (fun e : Equiv.Perm (Fin 4) => e 0 = 0)
  let score (e : Equiv.Perm (Fin 4)) := quadMass P {e 0,e 1} - quadMass P {e 0,e 3}
  obtain ⟨e,he,best⟩ := exists_max_image keep score ⟨Equiv.refl _,by simp [keep]⟩
  have fixed := (mem_filter.mp he).2
  have mid := best ((Equiv.swap 1 2).trans e) (by simp +decide [keep,Equiv.swap_apply_def,fixed])
  have low := best ((Equiv.swap 2 3).trans e) (by simp +decide [keep,Equiv.swap_apply_def,fixed])
  simp +decide only [score,Equiv.swap_apply_def,Equiv.trans_apply] at mid low
  exact ⟨e,fixed,(sub_le_sub_iff_left _).mp low,(sub_le_sub_iff_right _).mp mid⟩

/-- Fix the first site. The other three site labels index the balanced
partitions by their partner of zero. -/
theorem sorted_profile_fixed :
    ∃ (e : Equiv.Perm (Fin 4)) (s0 s1 s2 s3 a b c : ℝ), e 0 = 0 ∧
      0 ≤ s0 ∧ 0 ≤ s1 ∧ 0 ≤ s2 ∧ 0 ≤ s3 ∧ 0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧
      Profile P e s0 s1 s2 s3 a b c := by
  obtain ⟨e,fixed,low,mid⟩ := order_masses P
  exact ⟨e,_,_,_,_,_,_,_,fixed,quadMass_nonneg P _,quadMass_nonneg P _,
    quadMass_nonneg P _,quadMass_nonneg P _,quadMass_nonneg P _,low,mid,quad_profile P e⟩

theorem sorted_profile :
    ∃ (e : Equiv.Perm (Fin 4)) (s0 s1 s2 s3 a b c : ℝ),
      0 ≤ s0 ∧ 0 ≤ s1 ∧ 0 ≤ s2 ∧ 0 ≤ s3 ∧ 0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧
      Profile P e s0 s1 s2 s3 a b c := by
  obtain ⟨e,s0,s1,s2,s3,a,b,c,_,h⟩ := sorted_profile_fixed P
  exact ⟨e,s0,s1,s2,s3,a,b,c,h⟩

#print axioms quad_width
#print axioms quad_profile
#print axioms sorted_profile_fixed
#print axioms sorted_profile
end ATG.Geo
