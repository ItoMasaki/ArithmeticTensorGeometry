import GeoRateLimit

/-! Distinct integer coordinates suffice. Mark every row with a different
residue, then let the modulus grow. Dividing by the modulus recovers the
original placement in the limit, including coincident sites. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision Filter Topology Finset

variable {ι I : Type} [Fintype ι] {d : ℕ}

private def tag (i : ι) (_ : Fin d) : ℤ := ((Fintype.equivFin ι i).val : ℤ)

private def separateRows (z : ι → Fin d → ℤ) (n : ℕ) (i : ι) (j : Fin d) : ℤ :=
  tag i j + (n : ℤ) * z i j

private theorem rows_injective (z : ι → Fin d → ℤ) (hd : 0 < d)
    {n : ℕ} (hn : Fintype.card ι ≤ n) :
    Function.Injective (integerPlacement (separateRows z n)) := by
  intro i k eq
  let j : Fin d := ⟨0,hd⟩
  have same : separateRows z n i j = separateRows z n k j :=
    Int.cast_injective (α := ℝ) (congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) eq)
  have read (i : ι) : separateRows z n i j % (n:ℤ) = ((Fintype.equivFin ι i).val : ℤ) := by
    rw [separateRows,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.mpr ((Fintype.equivFin ι i).isLt.trans_le hn))
  apply (Fintype.equivFin ι).injective
  apply Fin.ext
  exact Int.ofNat_inj.mp (by rw [← read,← read,same])

private theorem rows_limit (z : ι → Fin d → ℤ) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • integerPlacement (separateRows z n))
      atTop (𝓝 (integerPlacement z)) := by
  have zero : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (zero.smul_const (integerPlacement (d := d) (ι := ι) tag)).add_const
    (integerPlacement z)
  rw [zero_smul,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  funext i
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  funext j
  change (n:ℝ)⁻¹ * (tag i j : ℝ) + (z i j : ℝ) = (n:ℝ)⁻¹ * (separateRows z n i j : ℝ)
  rw [separateRows,Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_add,
    inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

variable [DecidableEq ι] [Nonempty ι] [Fintype I] [DecidableEq I] [Nonempty I]

def DistinctIntegerRateTest (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty) : Prop :=
  ∀ d ≤ Fintype.card ι - 1, ∀ z : ι → Fin d → ℤ, Function.Injective (integerPlacement z) →
    (∀ i, 0 < hilbertWidth (S i) (hs i) (integerPlacement z)) →
    0 < hilbertWidth univ univ_nonempty (integerPlacement z) →
    PeakRateTest S (fun i => hilbertWidth (S i) (hs i) (integerPlacement z))
      (hilbertWidth univ univ_nonempty (integerPlacement z))

theorem integer_rate_iff_distinct (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty) :
    IntegerRateTest S hs ↔ DistinctIntegerRateTest S hs := by
  refine ⟨fun h d hd z _ => h d hd z,?_⟩
  intro test d hd z hw hp
  have dim : 0 < d := by
    by_contra! h
    have eq : (0:ℝ) • integerPlacement z = integerPlacement z := by
      funext i
      apply (EuclideanSpace.equiv (Fin d) ℝ).injective
      funext j
      exact False.elim ((Nat.not_lt_of_ge (h.trans (Nat.zero_le j.val))) j.isLt)
    have scale := (hilbert_geometry univ univ_nonempty).2.2.1 (integerPlacement z) 0 le_rfl
    rw [eq,zero_mul] at scale
    exact (not_le.mpr hp) scale.le
  let p (n : ℕ) := integerPlacement (separateRows z n)
  have lim (s : Finset ι) (h : s.Nonempty) :
      Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * hilbertWidth s h (p n)) atTop
        (𝓝 (hilbertWidth s h (integerPlacement z))) := by
    apply (((hilbert_width_continuous s h).tendsto _).comp (rows_limit z)).congr'
    exact Eventually.of_forall fun n =>
      (hilbert_geometry s h).2.2.1 (p n) _ (by positivity)
  have pos : ∀ᶠ n : ℕ in atTop, ∀ i, 0 < (n:ℝ)⁻¹ * hilbertWidth (S i) (hs i) (p n) :=
    eventually_all.mpr fun i => (lim _ (hs i)).eventually_const_lt (hw i)
  refine PeakRateTest.of_tendsto hw hp (fun i => lim _ (hs i)) (lim _ univ_nonempty)
    (Eventually.frequently ?_)
  filter_upwards [pos,(lim _ univ_nonempty).eventually_const_lt hp,
    eventually_ge_atTop (Fintype.card ι)] with n h hn hcard
  have nn : 0 ≤ (n:ℝ)⁻¹ := by positivity
  exact (test d hd _ (rows_injective z dim hcard)
    (fun i => pos_of_mul_pos_right (h i) nn) (pos_of_mul_pos_right hn nn)).smul nn

#print axioms integer_rate_iff_distinct
end ATG.Geo
