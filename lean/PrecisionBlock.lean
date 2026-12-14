import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! Simultaneous integer choices for the high-precision diagonal bound.
All widths and rates are real. The rounding loss is bounded independently
of the common block length. -/

noncomputable section
namespace ATG.Precision
open Finset

private theorem keep_one_less {a : ℝ} (ha : 0 ≤ a) :
    a ≤ ((⌈a⌉₊ - 1 : ℕ) : ℝ) + 1 := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  · rw [Nat.cast_sub (Nat.ceil_pos.mpr h), Nat.cast_one, sub_add_cancel]
    exact Nat.le_ceil a

/-- In each positive direction choose strictly fewer than the scaled target
copies, including when the scaled target is an integer. Zero directions cost
nothing. Reserve one extra bit of rounding for the lattice when present. -/
theorem separate {I : Type} [Fintype I] (width ρ : I → ℝ)
    (s ell delta overhead : ℝ) (lattice : Bool)
    (hw : ∀ i, 0 < width i) (hr : ∀ i, 0 ≤ ρ i)
    (hs : 0 ≤ s) (hl : 0 ≤ ell) (hd : 0 ≤ delta)
    (gap : s + ell*delta < ∑ i, ρ i * width i) :
    ∃ (h : ℕ) (t x : I → ℕ) (k : ℕ), 0 < h ∧
      (∀ i, ρ i = 0 → t i = 0) ∧
      (∀ i, 0 < ρ i → (t i : ℝ) < h*ρ i) ∧
      (∀ i, s*h ≤ (x i : ℝ)*width i) ∧
      (lattice = true → h*ell < (k : ℝ)) ∧
      (lattice = false → k = 0) ∧
      ∀ i, (x i : ℝ)*width i + overhead + k*delta < ∑ j, (t j : ℝ)*width j := by
  obtain ⟨h, hh⟩ := exists_nat_gt (max (0 : ℝ)
    ((2*(∑ i, width i) + overhead + delta) / ((∑ i, ρ i*width i) - (s + ell*delta))))
  have hp : 0 < (h : ℝ) := (le_max_left _ _).trans_lt hh
  have room := (div_lt_iff₀ (sub_pos.mpr gap)).mp ((le_max_right _ _).trans_lt hh)
  let t (i : I) := ⌈(h : ℝ)*ρ i⌉₊ - 1
  let x (i : I) := ⌈s*h / width i⌉₊
  let k := if lattice then ⌊(h : ℝ)*ell⌋₊ + 1 else 0
  refine ⟨h, t, x, k, by exact_mod_cast hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [t, hi]
  · intro i hi
    exact Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr (mul_pos hp hi)) Nat.one_pos)
  · intro i
    exact (div_le_iff₀ (hw i)).mp (Nat.le_ceil _)
  · intro yes
    simpa [k, yes] using Nat.lt_floor_add_one ((h : ℝ)*ell)
  · intro no
    simp [k, no]
  · intro i
    have reserve : (k : ℝ) ≤ h*ell + 1 := by
      have he := mul_nonneg hp.le hl
      unfold k
      split
      · simpa using add_le_add_left (Nat.floor_le he) (1 : ℝ)
      · simp only [Nat.cast_zero]
        exact add_nonneg he zero_le_one
    have lower : (h : ℝ)*(∑ j, ρ j*width j) ≤
        (∑ j, (t j : ℝ)*width j) + ∑ j, width j := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      rw [← mul_assoc]
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right
        (keep_one_less (mul_nonneg hp.le (hr j))) (hw j).le
    have cap : (x i : ℝ)*width i ≤ s*h + width i := by
      have hceil := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hs hp.le) (hw i).le)
      simpa only [add_mul, one_mul, div_mul_cancel₀ _ (hw i).ne'] using
        mul_le_mul_of_nonneg_right hceil.le (hw i).le
    have wi : width i ≤ ∑ j, width j :=
      single_le_sum (f := width) (fun j _ => (hw j).le) (mem_univ i)
    linarith only [room, lower, cap, wi, mul_le_mul_of_nonneg_right reserve hd]

/-- A readout dominating the log value of each direct summand bounds every
spectral ratio, hence also the ratio at a maximizing index. -/
theorem readout {I : Type} (width β : I → ℝ) (s : ℝ) (h : ℕ) (x : I → ℕ) (L : ℝ)
    (hw : ∀ i, 0 < width i) (hb : ∀ i, 0 ≤ β i)
    (hx : ∀ i, s*h ≤ (x i : ℝ)*width i)
    (hL : ∀ i, (x i : ℝ)*β i ≤ L) (i : I) :
    s*h*(β i / width i) ≤ L := by
  apply le_trans _ (hL i)
  rw [← mul_div_assoc, div_le_iff₀ (hw i), mul_right_comm (x i : ℝ)]
  exact mul_le_mul_of_nonneg_right (hx i) (hb i)

variable {I : Type} [Fintype I] [Nonempty I]

/-- The maximizing subset can depend on the ordinary spectral point.
Here `value i` is that point evaluated on the binary diagonal at `i`. -/
def ratio (width value : I → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => (Real.log (value i) / Real.log 2) / width i)

/-- A single nontrivial binary diagonal, such as the full-set diagonal
of value two, gives the strict positivity used for ordinary comparison. -/
theorem ratio_pos (width value : I → ℝ) (hw : ∀ i, 0 < width i)
    (hval : ∃ i, 1 < value i) : 0 < ratio width value := by
  obtain ⟨i, hi⟩ := hval
  exact (div_pos (div_pos (Real.log_pos hi) (Real.log_pos (by norm_num : (1:ℝ) < 2)))
    (hw i)).trans_le (le_sup' (fun j => (Real.log (value j) / Real.log 2) / width j) (mem_univ i))

/-- Evaluate the logarithm of the full finite sum of powers. -/
theorem direct_sum_readout (width value : I → ℝ) (s : ℝ) (h : ℕ) (x : I → ℕ)
    (hw : ∀ i, 0 < width i) (hv : ∀ i, 1 ≤ value i)
    (hx : ∀ i, s*h ≤ (x i : ℝ)*width i) :
    s*h*ratio width value ≤ Real.log (∑ i, value i ^ x i) / Real.log 2 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pos (i : I) : 0 < value i ^ x i := pow_pos (zero_lt_one.trans_le (hv i)) _
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty
    (fun i => (Real.log (value i) / Real.log 2) / width i)
  rw [ratio, hi]
  apply readout width (fun j => Real.log (value j) / Real.log 2) s h x _ hw
    (fun j => div_nonneg (Real.log_nonneg (hv j)) hp.le) hx _ i
  intro j
  rw [← mul_div_assoc, ← Real.log_pow]
  exact div_le_div_of_nonneg_right (Real.log_le_log (pos j)
    (single_le_sum (f := fun r => value r ^ x r) (fun r _ => (pos r).le) (mem_univ j))) hp.le

#print axioms separate
#print axioms readout
#print axioms ratio_pos
#print axioms direct_sum_readout
end ATG.Precision
