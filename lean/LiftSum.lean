import LiftCore

/-! Coordinate expansions and disjoint sums of restriction witnesses. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Finset

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K]
    {A B : ι → Type} [∀ i, Fintype (B i)]

/-- Each output coordinate uses one copy of a unit entry of the supply.
A single site carries the actual coefficient. -/
theorem Rep.dense [Nonempty ι] [∀ i, Fintype (A i)] {Y : Tensor B}
    {U : Data K A} {h : ℕ} (hy : ∃ y, Y y = 1) (hu : ∀ x, ‖U x‖ ≤ 2^h) :
    Rep Y U (Fintype.card (Key A)) h := by
  classical
  obtain ⟨y₀,hy₀⟩ := hy
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let f : Local K A B (Key A) := fun i j x y =>
    if x = j i ∧ y = y₀ i then (if i = i₀ then U j else 1) else 0
  refine ⟨Key A,inferInstance,f,le_rfl,?_,?_⟩
  · intro i j x y
    unfold f
    split
    · split
      · exact hu _
      · rw [norm_one]; exact one_le_pow₀ (by norm_num)
    · rw [norm_zero]; positivity
  · funext x
    unfold runK
    rw [sum_eq_single x]
    · rw [sum_eq_single y₀]
      · simp [f, hy₀]
      · intro y _ ne
        obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
        rw [prod_eq_zero (mem_univ i) (show f i x (x i) (y i) = 0 by simp [f,hi]),zero_mul]
      · simp
    · intro j _ ne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm ne)
      apply sum_eq_zero
      intro y _
      rw [prod_eq_zero (mem_univ i) (show f i j (x i) (y i) = 0 by simp [f,hi]),zero_mul]
    · simp

/-- The sum over branches uses their disjoint union of copy indices. -/
theorem Rep.sum {α : Type} [Fintype α] {Y : Tensor B} {U : α → Data K A} {m h : ℕ}
    (p : ∀ a, Rep Y (U a) m h) :
    Rep Y (fun x => ∑ a, U a x) (Fintype.card α * m) h := by
  classical
  unfold Rep at p
  choose J inst g size bound eq using p
  letI : ∀ a, Fintype (J a) := inst
  refine ⟨Σ a, J a, inferInstance, fun i j => g j.1 i j.2, ?_,
    fun i j => bound j.1 i j.2, ?_⟩
  · rw [Fintype.card_sigma]
    simpa using sum_le_sum (s := univ) (fun a _ => size a)
  · funext x
    rw [runK, Fintype.sum_sigma]
    exact sum_congr rfl fun a _ => congrFun (eq a) x

theorem Rep.zero_power (Y : Tensor B) (U : Data K A) :
    Rep (power Y 0) (powK U 0) 1 0 := by
  refine ⟨Unit, inferInstance, fun _ _ _ _ => 1, by simp, by simp, ?_⟩
  funext x
  simp [runK,powK,power,Key,Axis,Fintype.card_pi]

#print axioms Rep.dense
#print axioms Rep.sum
#print axioms Rep.zero_power
end ATG.Lift
