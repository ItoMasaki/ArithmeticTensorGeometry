import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Sequences

/-! Compactness and integer block sizes for the high-precision diagonal bound. -/

namespace ATG.Precision
open Filter Finset
open scoped Topology

variable {n : ℕ → ℕ}

/-- A linear deficit along a sequence of instances persists after passing to
a single subsequence for all sizes and both costs. The positive weight of the
second cost gives its boundedness even without a separate growth assumption. -/
theorem extract_limits {I : Type} [Fintype I] {width : I → ℝ} {delta ε : ℝ}
    {sizes : ℕ → I → ℝ} {c l : ℕ → ℝ}
    (hw : ∀ i, 0 < width i) (hd : 0 < delta) (he : 0 < ε)
    (grow : Tendsto n atTop atTop) (hs : ∀ m i, 0 ≤ sizes m i)
    (hc : ∀ m, 0 ≤ c m) (hl : ∀ m, 0 ≤ l m)
    (growth : (fun m => ∑ i, sizes m i) =O[atTop] (fun m => (n m : ℝ)))
    (fail : ∀ᶠ m in atTop, c m + l m * delta + ε * n m ≤ ∑ i, sizes m i * width i) :
    ∃ (σ : ℕ → ℕ) (ρ : I → ℝ) (p ell : ℝ), StrictMono σ ∧
      (∀ i, 0 ≤ ρ i) ∧ 0 ≤ p ∧ 0 ≤ ell ∧
      (∀ i, Tendsto (fun m => sizes (σ m) i / n (σ m)) atTop (𝓝 (ρ i))) ∧
      Tendsto (fun m => c (σ m) / n (σ m)) atTop (𝓝 p) ∧
      Tendsto (fun m => l (σ m) / n (σ m)) atTop (𝓝 ell) ∧
      p + ell * delta < ∑ i, ρ i * width i := by
  have scaled : ∀ᶠ m in atTop, c m / n m + l m / n m * delta + ε ≤
      ∑ i, sizes m i / n m * width i := by
    filter_upwards [fail, grow.eventually_gt_atTop 0] with m hm pos
    have hn : (0 : ℝ) < n m := Nat.cast_pos.mpr pos
    have h := div_le_div_of_nonneg_right hm hn.le
    rw [add_div, add_div, mul_div_cancel_right₀ _ hn.ne'] at h
    simp only [div_mul_eq_mul_div]
    simpa only [div_eq_mul_inv, sum_mul] using h
  obtain ⟨B, hB⟩ := growth.bound
  let W := ∑ i, B * width i
  let x (m : ℕ) := (fun i => sizes m i / n m, c m / n m, l m / n m)
  have bounded : ∀ᶠ m in atTop, x m ∈ Set.Icc 0 ((fun _ => B), W, W / delta) := by
    filter_upwards [hB, scaled, grow.eventually_gt_atTop 0] with m hb hgap pos
    have hn : (0 : ℝ) < n m := Nat.cast_pos.mpr pos
    rw [Real.norm_of_nonneg (sum_nonneg fun i _ => hs m i),
      Real.norm_of_nonneg hn.le] at hb
    have hs' (i) : sizes m i / n m ≤ B := (div_le_iff₀ hn).mpr
      ((single_le_sum (fun j _ => hs m j) (mem_univ i)).trans hb)
    have bound := hgap.trans (show (∑ i, sizes m i / n m * width i) ≤ W from
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs' i) (hw i).le)
    have ch := div_nonneg (hc m) hn.le
    have lh := div_nonneg (hl m) hn.le
    refine ⟨⟨fun i => div_nonneg (hs m i) hn.le, ch, lh⟩, hs', ?_, (le_div_iff₀ hd).mpr ?_⟩
    · linarith [mul_nonneg lh hd.le]
    · linarith
  obtain ⟨⟨ρ, p, ell⟩, hmem, σ, hσ, lim⟩ :=
    isCompact_Icc.tendsto_subseq' bounded.frequently
  have hr : ∀ i, Tendsto (fun m => sizes (σ m) i / n (σ m)) atTop (𝓝 (ρ i)) :=
    tendsto_pi_nhds.mp lim.fst_nhds
  have hp : Tendsto (fun m => c (σ m) / n (σ m)) atTop (𝓝 p) := lim.snd_nhds.fst_nhds
  have hl' : Tendsto (fun m => l (σ m) / n (σ m)) atTop (𝓝 ell) := lim.snd_nhds.snd_nhds
  refine ⟨σ, ρ, p, ell, hσ, hmem.1.1, hmem.1.2.1, hmem.1.2.2, hr, hp, hl', ?_⟩
  apply lt_of_lt_of_le (lt_add_of_pos_right _ he)
  exact le_of_tendsto_of_tendsto ((hp.add (hl'.mul_const delta)).add tendsto_const_nhds)
    (tendsto_finset_sum univ fun i _ => (hr i).mul_const (width i))
    (hσ.tendsto_atTop.eventually scaled)

variable {h : ℕ}

/-- A fixed positive block length yields unboundedly many whole blocks. -/
theorem floor_tendsto (grow : Tendsto n atTop atTop) (hh : 0 < h) :
    Tendsto (fun m => n m / h) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [grow.eventually (eventually_ge_atTop (b * h))] with m hm
  exact (Nat.le_div_iff_mul_le hh).mpr hm

/-- Discarding an incomplete block costs less than one block. -/
theorem floor_ratio (grow : Tendsto n atTop atTop) (hh : 0 < h) :
    Tendsto (fun m => (↑(n m / h) : ℝ) / n m) atTop (𝓝 (1 / (h : ℝ))) := by
  have hp : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have lim : Tendsto (fun m => 1 / (n m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp grow)
  have low : Tendsto (fun m => 1 / (h : ℝ) - 1 / (n m : ℝ)) atTop (𝓝 (1 / (h : ℝ))) :=
    by simpa using (tendsto_const_nhds (x := 1 / (h : ℝ))).sub lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [grow.eventually_gt_atTop 0] with m hm
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hp (Nat.cast_pos.mpr hm),
      add_mul, one_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a := n m) hh).le
  · filter_upwards [grow.eventually_gt_atTop 0] with m hm
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) hp, one_mul]
    exact_mod_cast Nat.div_mul_le_self (n m) h

variable {a : ℕ → ℝ} {r t : ℝ}

/-- A strictly smaller target fits eventually. A zero target fits at every
size, in particular when the corresponding limiting density vanishes. -/
theorem eventual_target (grow : Tendsto n atTop atTop) (hh : 0 < h)
    (ha : ∀ m, 0 ≤ a m) (lim : Tendsto (fun m => a m / n m) atTop (𝓝 r))
    (ht : t = 0 ∨ t < (h : ℝ) * r) :
    ∀ᶠ m in atTop, (↑(n m / h) : ℝ) * t ≤ a m := by
  rcases ht with rfl | ht
  · exact Eventually.of_forall fun m => by simpa using ha m
  have gap : 1 / (h : ℝ) * t < r := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀' (Nat.cast_pos.mpr hh)]
    exact ht
  filter_upwards [((floor_ratio grow hh).mul_const t).eventually_lt lim gap,
    grow.eventually_gt_atTop 0] with m hm hp
  rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hp)] at hm
  exact hm.le

/-- A strictly larger per-block allowance covers the original cost eventually. -/
theorem eventual_supply (grow : Tendsto n atTop atTop) (hh : 0 < h)
    (lim : Tendsto (fun m => a m / n m) atTop (𝓝 r)) (ht : (h : ℝ) * r < t) :
    ∀ᶠ m in atTop, a m < (↑(n m / h) : ℝ) * t := by
  have gap : r < 1 / (h : ℝ) * t := by
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀' (Nat.cast_pos.mpr hh)]
    exact ht
  filter_upwards [lim.eventually_lt ((floor_ratio grow hh).mul_const t) gap,
    grow.eventually_gt_atTop 0] with m hm hp
  rwa [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hp)] at hm

#print axioms extract_limits
#print axioms floor_tendsto
#print axioms floor_ratio
#print axioms eventual_target
#print axioms eventual_supply
end ATG.Precision
