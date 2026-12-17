import PrecisionBudgetSharp
import GeoExtension

/-! If a cut separates every demand label, all demand bits count in one
capacity inequality. For equal widths the budget overhead is then an
integer number of bits, even when the branch count is not a power of two. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I A : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A]

/-- The supply supports can be arbitrary. -/
theorem crossing_demand_bits (T : A → Finset ι) (S : I → Finset ι) (L : Finset ι)
    (hc : Cross L univ) (all : ∀ i, Cross L (T i)) {t : A → ℕ} {x : I → ℕ} {k : ℕ}
    (rel : target T t ≤ supply S x k) :
    ∃ i, ∑ j, t j ≤ x i + Nat.log 2 (Fintype.card I) + k := by
  have cap := monotone_capacity L rel
  rw [target_capacity,supply_capacity L S hc] at cap
  simp only [if_pos (all _)] at cap
  apply branch_bits_bound
  rw [prod_pow_eq_pow_sum]
  refine cap.trans (Nat.mul_le_mul_left _ (sum_le_sum fun i _ => ?_))
  apply Nat.pow_le_pow_right (by decide)
  split
  · exact le_rfl
  · exact Nat.zero_le _

variable [DecidableEq I]

theorem crossing_peak_integer (S : I → Finset ι) (L : Finset ι)
    (all : ∀ i, Cross L (S i)) {r δ : ℝ} (hr : 0 < r) (hδ : r ≤ δ) :
    PeakTest S (fun _ => r) δ (r * (Nat.log 2 (Fintype.card I) : ℝ)) := by
  have hc : Cross L univ := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨⟨a,_,ha⟩,b,_,hb⟩ := all i
    exact ⟨⟨a,mem_univ _,ha⟩,b,mem_univ _,hb⟩
  intro t x k rel
  obtain ⟨i,le⟩ := crossing_demand_bits S S L hc all rel
  have peak : (x i:ℝ) * r ≤ peakCost (fun _ => r) x :=
    le_sup' (fun j => (x j:ℝ) * r) (mem_univ i)
  have bound := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hr.le
  simp only [Nat.cast_sum,Nat.cast_add] at bound
  rw [demandCost,← sum_mul]
  linarith only [peak,bound,mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg k)]

theorem crossing_peak (S : I → Finset ι) (L : Finset ι)
    (all : ∀ i, Cross L (S i)) {r δ : ℝ} (hr : 0 < r) (hδ : r ≤ δ) :
    PeakTest S (fun _ => r) δ (r * bits (Fintype.card I)) := by
  have loss : (Nat.log 2 (Fintype.card I) : ℝ) ≤ bits (Fintype.card I) := by
    rw [← bits_pow,bits,bits]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.pow_log_le_self _ Fintype.card_pos.ne')))
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  intro t x k rel
  exact (crossing_peak_integer S L all hr hδ t x k rel).trans
    (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left loss hr.le) _) _)

/-- For example, all equal-length edges of a bipartite graph. -/
theorem Cuts.crossing_peak (P : Cuts ι) (S : I → Finset ι) (L : Finset ι)
    (all : ∀ i, Cross L (S i)) {r : ℝ} (hr : 0 < r) (hw : ∀ i, width P.w (S i) = r) :
    PeakTest S (fun i => width P.w (S i)) (width P.w univ)
      (r * (Nat.log 2 (Fintype.card I) : ℝ)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hδ : r ≤ width P.w univ := (hw i).symm.le.trans (width_mono P.w P.nn (subset_univ _))
  rw [show (fun j => width P.w (S j)) = fun _ => r from funext hw]
  exact crossing_peak_integer S L all hr hδ

#print axioms crossing_demand_bits
#print axioms crossing_peak_integer
#print axioms crossing_peak
#print axioms Cuts.crossing_peak
end ATG.Geo
