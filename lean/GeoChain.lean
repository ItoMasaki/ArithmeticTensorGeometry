import GeoRanges
import GeoLineFlat

/-! Simultaneous line realization for a finite chain of nonempty
supports. Fix a common origin, then give every other site the least
width of any support containing it, defaulting to the total width. -/
namespace ATG.Geo
open ATG.Precision Finset

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]

omit [DecidableEq ι] [Nonempty I] in
/-- A positive-width set containing the origin has a point distinct
from it that lies in none of the strictly narrower supports. -/
private theorem chain_point (P : Cuts ι) (S : I → Finset ι)
    (chain : ∀ i j, S i ⊆ S j ∨ S j ⊆ S i)
    {a : ι} (ha : ∀ i, a ∈ S i) {s : Finset ι} (pos : 0 < width P.w s) :
    ∃ b ∈ s, b ≠ a ∧ ∀ j, b ∈ S j → width P.w s ≤ width P.w (S j) := by
  classical
  let small := univ.filter fun i => width P.w (S i) < width P.w s
  by_cases h : small.Nonempty
  · obtain ⟨m,hm,largest⟩ := exists_max_image small (fun j => (S j).card) h
    have out : ¬ s ⊆ S m :=
      fun sub => (not_le.mpr (mem_filter.mp hm).2) (width_mono P.w P.nn sub)
    obtain ⟨b,hb,ne⟩ := not_subset.mp out
    refine ⟨b,hb,fun eq => ne (eq.symm ▸ ha m),fun j hj => ?_⟩
    by_contra! lt
    have sz := largest j (mem_filter.mpr ⟨mem_univ _,lt⟩)
    rcases chain j m with sub|sub
    · exact ne (sub hj)
    · exact ne ((eq_of_subset_of_card_le sub sz).symm ▸ hj)
  · have out : ¬ s ⊆ {a} := fun sub =>
      (not_le.mpr pos) ((width_mono P.w P.nn sub).trans_eq (width_singleton _ _))
    obtain ⟨b,hb,ne⟩ := not_subset.mp out
    refine ⟨b,hb,mt mem_singleton.mpr ne,fun j _ => ?_⟩
    exact le_of_not_gt fun lt => h ⟨j,mem_filter.mpr ⟨mem_univ _,lt⟩⟩

theorem chain_ranges (P : Cuts ι) (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty)
    (chain : ∀ i j, S i ⊆ S j ∨ S j ⊆ S i) :
    ∃ z : ι → ℝ, (∀ i, width (line z).w (S i) = width P.w (S i)) ∧
      width (line z).w univ = width P.w univ := by
  obtain ⟨m,_,least⟩ := exists_min_image univ (fun i => (S i).card) univ_nonempty
  obtain ⟨a,ham⟩ := hs m
  have ha (i : I) : a ∈ S i := by
    rcases chain m i with sub|sub
    · exact sub ham
    · exact (eq_of_subset_of_card_le sub (least i (mem_univ i))).symm ▸ ham
  let r (b : ι) (i : I) := if b ∈ S i then width P.w (S i) else width P.w univ
  let z (b : ι) := if b = a then 0 else univ.inf' univ_nonempty (r b)
  have za : z a = 0 := if_pos rfl
  have nn (b : ι) : 0 ≤ z b := by
    unfold z
    split
    · exact le_rfl
    · refine le_inf' _ _ fun i _ => ?_
      unfold r
      split <;> exact width_nonneg _ P.nn _
  have realize (s : Finset ι) (has : a ∈ s) (hi : ∀ b ∈ s, z b ≤ width P.w s) :
      width (line z).w s = width P.w s := by
    have ne : s.Nonempty := ⟨a,has⟩
    have zero : s.inf' ne z = 0 :=
      le_antisymm ((inf'_le z has).trans_eq za) (le_inf' _ _ fun b _ => nn b)
    rw [line_width z s ne,zero,sub_zero]
    refine le_antisymm (sup'_le _ _ hi) ?_
    rcases (width_nonneg _ P.nn s).eq_or_lt with h|h
    · exact h.symm.trans_le ((nn a).trans (le_sup' z has))
    obtain ⟨b,hb,ne',lo⟩ := chain_point P S chain ha h
    refine le_trans ?_ (le_sup' z hb)
    rw [show z b = univ.inf' univ_nonempty (r b) from if_neg ne']
    refine le_inf' _ _ fun i _ => ?_
    unfold r
    split
    · exact lo i ‹_›
    · exact width_mono _ P.nn (subset_univ s)
  refine ⟨z,fun i => realize _ (ha i) ?_,realize _ (mem_univ a) ?_⟩
  · intro b hb
    unfold z
    split
    · exact width_nonneg _ P.nn _
    · exact (inf'_le (r b) (mem_univ i)).trans_eq (if_pos hb)
  · intro b _
    unfold z
    split
    · exact width_nonneg _ P.nn _
    · refine (inf'_le (r b) (mem_univ m)).trans ?_
      unfold r
      split
      · exact width_mono _ P.nn (subset_univ _)
      · exact le_rfl

theorem chain_target [Nonempty ι] [DecidableEq I] (P : Cuts ι) (S : I → Finset ι)
    (hs : ∀ i, (S i).Nonempty) (hp : 0 < width P.w univ)
    (chain : ∀ i j, S i ⊆ S j ∨ S j ⊆ S i) : P.TargetTest S := by
  obtain ⟨z,same,eq⟩ := chain_ranges P S hs chain
  exact target_of_ranges P S hs hp z same eq.le

/-- The chain realizes the selector width too, so the extension has
the prescribed scale even when the largest support is proper. -/
theorem chain_flat [Nonempty ι] [DecidableEq I] (P : Cuts ι) (S : I → Finset ι)
    (hs : ∀ i, (S i).Nonempty) (hp : 0 < width P.w univ)
    (chain : ∀ i j, S i ⊆ S j ∨ S j ⊆ S i) :
    ∃ F : Flat S (fun i => width P.w (S i)) (width P.w univ), F.scale = width P.w univ := by
  obtain ⟨z,same,eq⟩ := chain_ranges P S hs chain
  have pos : 0 < width (line z).w univ := eq.symm ▸ hp
  rw [← funext same,← eq]
  exact ⟨lineFlat pos S hs,rfl⟩

#print axioms chain_flat
#print axioms chain_ranges
#print axioms chain_target
end ATG.Geo
