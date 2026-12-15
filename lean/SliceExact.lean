import SliceCount
import SliceGram
import SliceLower
import SlicePower
import SliceSelect
import SliceSites

/-! Exact slice rank for shared-label tensors. The site index type can
be any finite nonempty type. Even for more than three sites only a
single site may be separated by each slice. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Precision ATG.Geo Finset
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  (S : I → Finset ι) (d : I → ℕ) (hd : ∀ p, 0 < d p) (n : ℕ)

include hd

theorem labels_lower_real {J : ι → Type} [∀ i, Fintype (J i)]
    (h : HasSlices (fun x => (power (labels S d).entries n x : ℝ)) J) :
    1 ≤ ∑ i, (Fintype.card (J i) : ℝ) / (siteDim S d i ^ n : ℕ) := by
  obtain ⟨gram,pos⟩ := labels_gram (core S) d hd (core_shared S)
  obtain ⟨iso,positive⟩ := gram_power gram pos n
  have pinned := (pin_power_map_iff S d hd n J (fun q : ℚ => (q : ℝ))).mp h
  simpa only [siteDim_power] using weighted_lower iso positive pinned

theorem labels_lower {J : ι → Type} [∀ i, Fintype (J i)]
    (h : HasSlices (power (labels S d).entries n) J) :
    1 ≤ ∑ i, (Fintype.card (J i) : ℝ) / (siteDim S d i ^ n : ℕ) :=
  labels_lower_real S d hd n h.real

variable [Nonempty ι]

/-- The smallest effective axis gives an optimal rational decomposition.
This also supplies an upper bound over the reals. -/
theorem labels_rank :
    IsLeast (counts (power (labels S d).entries n))
      (univ.inf' univ_nonempty fun i => siteDim S d i ^ n) := by
  constructor
  · obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty fun i => siteDim S d i ^ n
    obtain ⟨J,inst,h,eq⟩ := one_axis (power (labels (core S) d).entries n) i
    refine ⟨J,inst,(pin_power_iff S d hd n J).mpr h,?_⟩
    rw [eq, siteDim_power, hi]
  · rintro r ⟨J,inst,h,rfl⟩
    exact min_le_total _ _ (fun i => pow_pos (siteDim_pos S d hd i) n)
      (labels_lower S d hd n h)

theorem labels_rank_real :
    IsLeast (counts (fun x => (power (labels S d).entries n x : ℝ)))
      (univ.inf' univ_nonempty fun i => siteDim S d i ^ n) := by
  constructor
  · obtain ⟨J,inst,h,eq⟩ := (labels_rank S d hd n).1
    exact ⟨J,inst,h.real,eq⟩
  · rintro r ⟨J,inst,h,rfl⟩
    exact min_le_total _ _ (fun i => pow_pos (siteDim_pos S d hd i) n)
      (labels_lower_real S d hd n h)

omit hd in
theorem target_rank (t : I → ℕ) :
    IsLeast (counts (power (target S t).entries n))
      (univ.inf' univ_nonempty fun i => capacity {i} (target S t) ^ n) := by
  simp_rw [← siteDim_target]
  exact labels_rank S (fun p => 2 ^ t p) (fun _ => by positivity) n

#print axioms labels_lower_real
#print axioms labels_lower
#print axioms labels_rank
#print axioms labels_rank_real
#print axioms target_rank
end ATG.Slices
