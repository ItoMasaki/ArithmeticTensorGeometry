import PartitionBase

/-! Precision by itself cannot force many partition terms. Consecutive
powers separated by q bits give a single product whose errors are
entirely high on one side of the diagonal and low on the other. -/
namespace ATG.Partition
open ATG.ModOrder ATG.Geo Finset

private theorem ratio_close (q a b : ℕ) :
    Close q (if a = b then 1 else 0) ((2 : ℚ)^(q*a) * ((2 : ℚ)^(q*b))⁻¹) := by
  rcases lt_trichotomy a b with lt | rfl | gt
  · have le : q*a + q ≤ q*b := by
      simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left q (Nat.succ_le_of_lt lt)
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le le
    rw [if_neg lt.ne,eq,Nat.add_assoc,pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity),one_mul]
    refine ⟨0,-((2 : ℚ)^(q+k))⁻¹,High.zero _,?_,by simp⟩
    apply Low.mono (a := q+k) _ (Nat.le_add_right _ _)
    unfold Low
    rw [abs_neg, abs_of_pos (by positivity)]
  · rw [if_pos rfl,mul_inv_cancel₀ (by positivity)]
    exact ⟨0,0,High.zero _,Low.zero _,by simp⟩
  · have le : q*b + q ≤ q*a := by
      simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left q (Nat.succ_le_of_lt gt)
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le le
    rw [if_neg gt.ne',eq,Nat.add_assoc,pow_add,mul_comm ((2 : ℚ)^(q*b)),mul_assoc,
      mul_inv_cancel₀ (by positivity),mul_one]
    refine ⟨-((2 : ℚ)^(q+k)),0,?_,Low.zero _,by simp⟩
    exact High.mono (a := q+k) ⟨-1,by simp⟩ (Nat.le_add_right _ _)

/-- At any prescribed precision, allowing unbounded height admits a
single-term approximation of a diagonal of any size. -/
theorem unbounded_diagonal (d q : ℕ) :
    ∃ Y : Tensor (fun _ : Fin 4 => Fin d),
      HasPartition Y (fun _ : Unit => ({0} : Finset (Fin 4))) ∧
      Accuracy q (fun x => if ∀ i, x i = x 3 then 1 else 0) Y := by
  let f : (Fin 4 → Fin d) → ℚ := fun x => 2^(q*(x 0).val)
  let g : (Fin 4 → Fin d) → ℚ := fun x =>
    if x 1 = x 3 ∧ x 2 = x 3 then ((2 : ℚ)^(q*(x 3).val))⁻¹ else 0
  refine ⟨fun x => f x * g x,?_,?_⟩
  · refine (fixed_iff (by unfold Cross; decide)).mpr
      ⟨fun _ => f,fun _ => g,fun x y => ?_⟩
    simp [f,g,mix]
  · intro x
    have eq : (∀ i, x i = x 3) ↔ x 0 = x 3 ∧ x 1 = x 3 ∧ x 2 = x 3 := by
      simp [Fin.forall_fin_succ]
    by_cases h : x 1 = x 3 ∧ x 2 = x 3
    · simpa only [eq,h,and_true,f,g,if_true,← Fin.ext_iff] using
        ratio_close q (x 0).val (x 3).val
    · simp only [eq,h,and_false,g,if_false,mul_zero]
      exact ⟨0,0,High.zero _,Low.zero _,by simp⟩

#print axioms unbounded_diagonal
end ATG.Partition
