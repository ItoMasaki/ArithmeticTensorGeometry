import LiftBudgetSlots
import LiftBudgetHistory

noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Precision ATG.Lift Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type} [∀ i, Fintype (B i)] {Y : Tensor B}
    {m h w : ℕ}

/-- Split a list among slots by embedding the *occurrences*. Even equal
terms at different indices contribute separately. -/
theorem distribute {T J : Type} [Fintype J] (paths : List T) (U : T → Data ℝ A)
    (rows : ∀ t ∈ paths, Rep Y (U t) m h) (size : paths.length ≤ Fintype.card J * w) :
    ∃ V : J → Data ℝ A, (∀ j, Rep Y (V j) (w*m) h) ∧
      ∀ x, (paths.map (fun t => U t x)).sum = ∑ j, V j x := by
  classical
  have le : Fintype.card (Fin paths.length) ≤ Fintype.card (J × Fin w) := by
    simpa using size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let f := fun i : Fin paths.length => U paths[i.val]
  let W : J × Fin w → Data ℝ A := Function.extend e f 0
  have outside (j) (hj : j ∉ Set.range e) : W j = 0 := Function.extend_apply' _ _ j hj
  have inside (i) : W (e i) = f i := e.injective.extend_apply _ _ _
  have all (j) : Rep Y (W j) m h := by
    by_cases inRange : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := inRange
      rw [inside]
      exact rows _ (List.getElem_mem _)
    rw [outside j inRange]
    exact ⟨Empty,inferInstance,fun _ _ _ _ => 0,by simp,by simp,by funext x; simp [runK]⟩
  refine ⟨fun j x => ∑ i, W (j,i) x,fun j => ?_,fun x => ?_⟩
  · simpa using Rep.sum (fun i => all (j,i))
  · have eq : ∑ i, f i x = ∑ j, W j x := by
      apply Fintype.sum_of_injective e e.injective
      · intro j hj
        rw [outside _ hj]
        rfl
      · intro i
        rw [inside]
    rw [Fintype.sum_prod_type] at eq
    simpa only [f,Fin.sum_univ_fun_getElem paths (fun t => U t x)] using eq

theorem budget {b l g cut M q H₀ k D a : ℕ} (hm : M ≤ H₀*b)
    (hb : 1 ≤ b) (over : l*(g+1) ≤ b) :
    2^b * copies a b l g cut M q ≤ 2^(3*b) * (a+1)^(cut+M/q) ∧
    height D b k M ≤ D*(H₀+4*k+4)*b := by
  constructor
  · unfold copies
    rw [← mul_assoc,← pow_add]
    have e := Nat.mul_le_mul_left l (Nat.add_le_add_right (min_le_left g b) 1)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  · unfold height
    rw [mul_assoc D (H₀+4*k+4)]
    apply Nat.mul_le_mul_left
    nlinarith only [hm,hb,Nat.mul_le_mul_left k hb]

#print axioms distribute
#print axioms budget
end ATG.Shared.Budgeted
