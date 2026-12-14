import PrecisionLimit
import PrecisionBlock

/-! A positive linear gap yields one integer comparison repeated along
a subsequence, with strictly enough room for both costs. -/

namespace ATG.Precision
open Filter

variable {I : Type} [Fintype I] {width : I → ℝ} {delta : ℝ}
  {n : ℕ → ℕ} {sizes : ℕ → I → ℝ} {c l : ℕ → ℝ}

/-- Choose fixed target and source exponents, selector bits and a per-block
budget. Only the number of whole blocks varies along the subsequence. -/
theorem fixed_blocks (overhead : ℝ) (lattice : Bool)
    (hw : ∀ i, 0 < width i) (hd : 0 < delta) (grow : Tendsto n atTop atTop)
    (hs : ∀ m i, 0 ≤ sizes m i) (hc : ∀ m, 0 ≤ c m) (hl : ∀ m, 0 ≤ l m)
    (growth : (fun m => ∑ i, sizes m i) =O[atTop] (fun m => (n m : ℝ)))
    {ε : ℝ} (he : 0 < ε)
    (fail : ∀ᶠ m in atTop, c m + l m * delta + ε * n m ≤ ∑ i, sizes m i * width i) :
    ∃ (σ b : ℕ → ℕ) (t x : I → ℕ) (k : ℕ) (s : ℝ),
      Tendsto σ atTop atTop ∧ Tendsto b atTop atTop ∧
      (∀ m, b m ≤ n (σ m)) ∧
      (∀ᶠ m in atTop, ∀ i, (b m : ℝ) * t i ≤ sizes (σ m) i) ∧
      (∀ᶠ m in atTop, c (σ m) < (b m : ℝ) * s) ∧
      (∀ i, s ≤ (x i : ℝ) * width i) ∧
      (lattice = true → ∀ᶠ m in atTop, l (σ m) < (b m : ℝ) * k) ∧
      (lattice = false → k = 0) ∧
      ∀ i, (x i : ℝ) * width i + overhead + k * delta < ∑ j, (t j : ℝ) * width j := by
  obtain ⟨σ, ρ, p, ell, hσ, hr, hp, hell, rlim, plim, llim, gap⟩ :=
    extract_limits hw hd he grow hs hc hl growth fail
  obtain ⟨q, pq, room⟩ := exists_between (lt_sub_iff_add_lt.mpr gap)
  obtain ⟨h, t, x, k, hh, zero, target, source, selector, none, sep⟩ :=
    separate width ρ q ell delta overhead lattice hw hr (hp.trans pq.le) hell hd.le
      (lt_sub_iff_add_lt.mp room)
  have sub : Tendsto (fun m => n (σ m)) atTop atTop := grow.comp hσ.tendsto_atTop
  refine ⟨σ, fun m => n (σ m) / h, t, x, k, h * q, hσ.tendsto_atTop, floor_tendsto sub hh,
    fun _ => Nat.div_le_self _ _, ?_, ?_, ?_, ?_, none, sep⟩
  · refine eventually_all.mpr fun i => ?_
    refine eventual_target (a := fun m => sizes (σ m) i) sub hh (fun m => hs (σ m) i)
      (rlim i) ?_
    rcases (hr i).eq_or_lt with hi | hi
    · exact Or.inl (Nat.cast_eq_zero.mpr (zero i hi.symm))
    · exact Or.inr (target i hi)
  · exact eventual_supply (a := c ∘ σ) sub hh plim (mul_lt_mul_of_pos_left pq (Nat.cast_pos.mpr hh))
  · rw [mul_comm (h : ℝ) q]
    exact source
  · exact fun yes => eventual_supply (a := l ∘ σ) sub hh llim (selector yes)

#print axioms fixed_blocks
end ATG.Precision
