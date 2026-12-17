import GeoSpan
import PrecisionRateLimit

/-! The positive rate test for a fixed finite support family only needs to be
proved on integer-coordinate configurations. The dimension is bounded by the
number of sites minus one. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Filter Topology Finset

variable {ι I E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hilbert_width_continuous (s : Finset ι) (hs : s.Nonempty) :
    Continuous (fun p : ι → E => hilbertWidth s hs p) := by
  apply LipschitzWith.continuous (K := s.card)
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Real.dist_eq]
  refine ((hilbert_geometry s hs).2.2.2 p q).trans ?_
  simpa using sum_le_sum (s := s) (fun i _ => dist_le_pi_dist p q i)

/-- An anchor at the origin leaves at most one spanning vector per other site. -/
theorem finite_site_compression [Nonempty ι] (p : ι → E) :
    ∃ d ≤ Fintype.card ι - 1, ∃ q : ι → EuclideanSpace ℝ (Fin d),
      ∀ i j, dist (p i) (p j) = dist (q i) (q j) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty ι›
  let r (i : {x : ι // x ≠ a}) := p i - p a
  let V := Submodule.span ℝ (Set.range r)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range r)
  have mem (i : ι) : p i - p a ∈ V := by
    by_cases h : i = a
    · rw [h,sub_self]
      exact V.zero_mem
    exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩
  let u (i : ι) : V := ⟨_,mem i⟩
  let e := (stdOrthonormalBasis ℝ V).repr
  refine ⟨Module.finrank ℝ V,?_,fun i => e (u i),fun i j => ?_⟩
  · refine (finrank_span_le_card (R := ℝ) (Set.range r)).trans ?_
    rw [Set.toFinset_card]
    exact (Fintype.card_range_le r).trans (by simp)
  · rw [e.isometry.dist_eq]
    exact (dist_sub_right (p i) (p j) (p a)).symm

variable {d : ℕ}

def integerPlacement (z : ι → Fin d → ℤ) : ι → EuclideanSpace ℝ (Fin d) :=
  fun i => (EuclideanSpace.equiv (Fin d) ℝ).symm fun j => (z i j : ℝ)

private theorem floor_limit (x : ℝ) :
    Tendsto (fun a : ℝ => a⁻¹ * (⌊a*x⌋ : ℝ)) atTop (𝓝 x) := by
  have low : Tendsto (fun a : ℝ => x - a⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    rw [le_inv_mul_iff₀ ha,mul_sub,mul_inv_cancel₀ ha.ne']
    exact (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one (a*x))).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    rw [inv_mul_le_iff₀ ha]
    exact Int.floor_le _

omit [Fintype ι] in
private theorem placement_limit (p : ι → EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun a : ℝ => a⁻¹ • integerPlacement (fun i j => ⌊a * p i j⌋)) atTop (𝓝 p) := by
  apply tendsto_pi_nhds.mpr
  intro i
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have h : Tendsto (fun a : ℝ => fun j => a⁻¹ * (⌊a * p i j⌋ : ℝ)) atTop (𝓝 (e (p i))) :=
    tendsto_pi_nhds.mpr (fun j => floor_limit (p i j))
  have he := (e.symm.continuous.tendsto (e (p i))).comp h
  rw [e.symm_apply_apply] at he
  simpa only [Function.comp_def,Pi.smul_apply,integerPlacement,← map_smul] using he

variable [DecidableEq ι] [Nonempty ι] [Fintype I] [DecidableEq I] [Nonempty I]
    {S : I → Finset ι}

/-- This condition concerns only integer tables of bounded dimension.
The weights are their exact geometric widths, which may be irrational. -/
def IntegerRateTest (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty) : Prop :=
  ∀ d ≤ Fintype.card ι - 1, ∀ z : ι → Fin d → ℤ,
    (∀ i, 0 < hilbertWidth (S i) (hs i) (integerPlacement z)) →
    0 < hilbertWidth univ univ_nonempty (integerPlacement z) →
    PeakRateTest S (fun i => hilbertWidth (S i) (hs i) (integerPlacement z))
      (hilbertWidth univ univ_nonempty (integerPlacement z))

theorem euclidean_rate_of_integer {hs : ∀ i, (S i).Nonempty} (test : IntegerRateTest S hs)
    (hd : d ≤ Fintype.card ι - 1) (p : ι → EuclideanSpace ℝ (Fin d))
    (hw : ∀ i, 0 < hilbertWidth (S i) (hs i) p)
    (hp : 0 < hilbertWidth univ univ_nonempty p) :
    PeakRateTest S (fun i => hilbertWidth (S i) (hs i) p) (hilbertWidth univ univ_nonempty p) := by
  let z (a : ℝ) (i : ι) (j : Fin d) := ⌊a * p i j⌋
  let q (a : ℝ) := a⁻¹ • integerPlacement (z a)
  have lim (s : Finset ι) (h : s.Nonempty) :
      Tendsto (fun a => hilbertWidth s h (q a)) atTop (𝓝 (hilbertWidth s h p)) :=
    ((hilbert_width_continuous s h).tendsto p).comp (placement_limit p)
  have pos : ∀ᶠ a in atTop, ∀ i, 0 < hilbertWidth (S i) (hs i) (q a) :=
    eventually_all.mpr fun i => (lim _ (hs i)).eventually_const_lt (hw i)
  refine PeakRateTest.of_tendsto hw hp (fun i => lim _ (hs i)) (lim _ univ_nonempty)
    (Eventually.frequently ?_)
  filter_upwards [pos,(lim _ univ_nonempty).eventually_const_lt hp,eventually_gt_atTop (0:ℝ)]
    with a h ha hpos
  have scale (s : Finset ι) (h : s.Nonempty) :
      hilbertWidth s h (q a) = a⁻¹ * hilbertWidth s h (integerPlacement (z a)) :=
    (hilbert_geometry s h).2.2.1 _ _ (inv_pos.mpr hpos).le
  simp only [scale] at h ha ⊢
  have ia := inv_pos.mpr hpos
  exact (test d hd (z a) (fun i => pos_of_mul_pos_right (h i) ia.le)
    (pos_of_mul_pos_right ha ia.le)).smul ia.le

theorem hilbert_rate_of_integer {hs : ∀ i, (S i).Nonempty} (test : IntegerRateTest S hs)
    (p : ι → E) (hw : ∀ i, 0 < hilbertWidth (S i) (hs i) p)
    (hp : 0 < hilbertWidth univ univ_nonempty p) :
    PeakRateTest S (fun i => hilbertWidth (S i) (hs i) p) (hilbertWidth univ univ_nonempty p) := by
  obtain ⟨d,hd,q,hq⟩ := finite_site_compression p
  simp only [hilbert_congr _ _ p q hq] at hw hp ⊢
  exact euclidean_rate_of_integer test hd q hw hp

theorem hilbert_rate_iff_integer (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty) :
    (∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p : ι → F),
      (∀ i, 0 < hilbertWidth (S i) (hs i) p) → 0 < hilbertWidth univ univ_nonempty p →
      PeakRateTest S (fun i => hilbertWidth (S i) (hs i) p) (hilbertWidth univ univ_nonempty p))
      ↔ IntegerRateTest S hs := by
  constructor
  · exact fun h d _ z => h _ (integerPlacement z)
  · exact fun test _ _ _ p => hilbert_rate_of_integer test p

#print axioms hilbert_rate_iff_integer
#print axioms hilbert_width_continuous
#print axioms finite_site_compression
#print axioms euclidean_rate_of_integer
#print axioms hilbert_rate_of_integer
end ATG.Geo
