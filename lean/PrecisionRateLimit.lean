import PrecisionBudget

/-! Positive rate comparisons are stable under limits. No uniform bound
on the additive constants along the approximating family is needed. -/
noncomputable section
namespace ATG.Precision
open Filter Topology Finset

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    [DecidableEq I] {S : I → Finset ι} {w : I → ℝ} {δ : ℝ}

theorem PeakRateTest.smul (test : PeakRateTest S w δ) {a : ℝ} (ha : 0 ≤ a) :
    PeakRateTest S (fun i => a * w i) (a * δ) := by
  intro ε hε
  obtain ⟨C,h⟩ := test ε hε
  refine ⟨a*C,fun t x k rel => ?_⟩
  have demand : demandCost (fun i => a * w i) t = a * demandCost w t := by
    rw [demandCost,demandCost,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  obtain ⟨i,hi⟩ := peak_at w x
  have price : a * peakCost w x ≤ peakCost (fun j => a * w j) x := by
    rw [hi,mul_left_comm]
    exact cost_le_peak (fun j => a * w j) x i
  rw [demand]
  refine (mul_le_mul_of_nonneg_left (h t x k rel) ha).trans ?_
  rw [mul_add,mul_left_comm a,mul_add,mul_left_comm a (k:ℝ)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right price _) (by positivity)) _

/-- One nearby valid test suffices per relative tolerance. The index chosen
here may depend on that tolerance but is independent of the comparison. -/
theorem PeakRateTest.of_tendsto {α : Type*} {l : Filter α}
    {v : α → I → ℝ} {d : α → ℝ} (hw : ∀ i, 0 < w i) (hp : 0 < δ)
    (hv : ∀ i, Tendsto (fun j => v j i) l (𝓝 (w i))) (hd : Tendsto d l (𝓝 δ))
    (tests : ∃ᶠ j in l, PeakRateTest S (v j) (d j)) : PeakRateTest S w δ := by
  intro ε he
  obtain ⟨q,hq,lo,hi⟩ := exists_rat_pow_btwn (n := 3) (by decide)
    (show (1:ℝ) < 1+ε from lt_add_of_pos_right _ he) (by positivity)
  let a := (q:ℝ)
  have ha : 0 < a := by unfold a; exact_mod_cast hq
  have one : 1 < a := by
    refine lt_of_not_ge fun h => ?_
    exact (not_le.mpr lo) (pow_le_one₀ ha.le h)
  have up : ∀ᶠ j in l, ∀ i, v j i < a*w i :=
    eventually_all.mpr fun i => (hv i).eventually_lt_const (lt_mul_of_one_lt_left (hw i) one)
  have down : ∀ᶠ j in l, ∀ i, w i < a*v j i :=
    eventually_all.mpr fun i => ((hv i).const_mul a).eventually_const_lt
      (lt_mul_of_one_lt_left (hw i) one)
  have sel : ∀ᶠ j in l, d j < a*δ :=
    hd.eventually_lt_const (lt_mul_of_one_lt_left hp one)
  obtain ⟨j,test,upper,lower,price⟩ := (tests.and_eventually (up.and (down.and sel))).exists
  obtain ⟨C,h⟩ := test (a-1) (sub_pos.mpr one)
  refine ⟨a*C,fun t x k rel => ?_⟩
  have demand : demandCost w t ≤ a * demandCost (v j) t := by
    rw [demandCost,demandCost,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left (lower i).le (Nat.cast_nonneg _)
  have peak : peakCost (v j) x ≤ a * peakCost w x := by
    obtain ⟨i,eq⟩ := peak_at (v j) x
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (upper i).le (Nat.cast_nonneg (x i))).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cost_le_peak w x i) ha.le
  have cost : peakCost (v j) x + (k:ℝ) * d j ≤ a * (peakCost w x + (k:ℝ) * δ) := by
    rw [mul_add,mul_left_comm a (k:ℝ)]
    exact add_le_add peak (mul_le_mul_of_nonneg_left price.le (Nat.cast_nonneg k))
  have bound := h t x k rel
  rw [add_sub_cancel] at bound
  refine demand.trans ((mul_le_mul_of_nonneg_left bound ha.le).trans ?_)
  rw [mul_add]
  refine add_le_add_right ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left cost ha.le) ha.le).trans ?_) _
  rw [← mul_assoc,← mul_assoc,← pow_two,← pow_succ]
  exact mul_le_mul_of_nonneg_right hi.le (add_nonneg (peak_nonneg hw _)
    (mul_nonneg (Nat.cast_nonneg k) hp.le))

#print axioms PeakRateTest.smul
#print axioms PeakRateTest.of_tendsto
end ATG.Precision
