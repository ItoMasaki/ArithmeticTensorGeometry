import SliceBase
import PrecisionLabels

/-! A label shared by at least two readers is determined by the
other readers when one coordinate is removed. The resulting rows have
disjoint support. Permuting letters at all readers preserves agreement
and makes the squared norms of all rows equal. -/
noncomputable section
namespace ATG.Slices
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [DecidableEq ι] {S : I → Finset ι} {d : I → ℕ}

private theorem row_permutation (i : ι) (a b : Readings S d i) :
    ∃ e : Equiv.Perm (Key (Readings S d)),
      (∀ x, e x i = b ↔ x i = a) ∧ (∀ x, Agree S d (e x) ↔ Agree S d x) := by
  let swap (p : I) : Equiv.Perm (Fin (d p)) :=
    if h : i ∈ S p then Equiv.swap (a p h) (b p h) else Equiv.refl _
  let row (j : ι) : Equiv.Perm (Readings S d j) :=
    Equiv.piCongrRight fun p => Equiv.piCongrRight fun _ => swap p
  have sends : row i a = b := by
    funext p h
    change swap p (a p h) = b p h
    simp only [swap,dif_pos h,Equiv.swap_apply_left]
  refine ⟨Equiv.piCongrRight row,?_,?_⟩
  · intro x
    change row i (x i) = b ↔ _
    rw [← sends,Equiv.apply_eq_iff_eq]
  · intro x
    exact ⟨fun h p j k hj hk => (swap p).injective (h p j k hj hk),
      fun h p j k hj hk => congrArg (swap p) (h p j k hj hk)⟩

private theorem forced (shared : ∀ p i, i ∈ S p → ∃ j ∈ S p, j ≠ i)
    {x : Key (Readings S d)} (hx : Agree S d x) (i : ι) (b : Readings S d i)
    (hy : Agree S d (Function.update x i b)) : x i = b := by
  funext p hi
  obtain ⟨j,hj,ne⟩ := shared p i hi
  have eq := hy p j i hj hi
  rw [Function.update_of_ne ne,Function.update_self] at eq
  exact (hx p i j hi hj).trans eq

variable [Fintype ι] [Fintype I] [DecidableEq I]

private theorem row_energy (i : ι) (a : Readings S d i) :
    let X := fun x => ((labels S d).entries x : ℝ)
    (∑ x : Key (labels S d).axis, if x i = a then X x * X x else 0) =
      mass X / (Fintype.card ((labels S d).axis i) : ℝ) := by
  intro X
  let E (u : (labels S d).axis i) :=
    ∑ x : Key (labels S d).axis, if x i = u then X x * X x else 0
  have same (b : (labels S d).axis i) : E a = E b := by
    obtain ⟨e,coord,ok⟩ := row_permutation i a b
    apply Fintype.sum_equiv e
    intro x
    have keeps : X (e x) = X x := by simp [X,labels,ok x]
    by_cases h : x i = a <;> simp [keeps,coord x,h]
  have pos : 0 < Fintype.card ((labels S d).axis i) := Fintype.card_pos_iff.mpr ⟨a⟩
  apply (eq_div_iff (Nat.cast_pos.mpr pos : (0:ℝ) < _).ne').mpr
  calc
    E a * Fintype.card ((labels S d).axis i) =
        ∑ _b : (labels S d).axis i, E a := by simp [mul_comm]
    _ = ∑ b, E b := sum_congr rfl fun b _ => same b
    _ = mass X := by
      unfold E
      rw [sum_comm]
      simp [mass]

theorem labels_gram (S : I → Finset ι) (d : I → ℕ) (hd : ∀ p, 0 < d p)
    (shared : ∀ p i, i ∈ S p → ∃ j ∈ S p, j ≠ i) :
    Isotropic (fun x => ((labels S d).entries x : ℝ)) ∧
      0 < mass (fun x => ((labels S d).entries x : ℝ)) := by
  constructor
  · intro i a b
    by_cases eq : a = b
    · subst b
      rw [if_pos rfl,← row_energy i a]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x i = a
      · rw [Function.update_eq_self_iff.mpr h.symm]
      · simp [h]
    · rw [if_neg eq]
      refine sum_eq_zero fun x _ => ?_
      by_cases h : x i = a
      · have imp : Agree S d x → ¬ Agree S d (Function.update x i b) :=
          fun hx hy => eq (h.symm.trans (forced shared hx i b hy))
        by_cases hx : Agree S d x
        · simp [labels,imp hx]
        · simp [labels,hx]
      · simp [h]
  · let x : Key (labels S d).axis := fun _ p _ => ⟨0,hd p⟩
    have ax : Agree S d x := fun _ _ _ _ _ => rfl
    refine sum_pos' (fun _ _ => mul_self_nonneg _) ⟨x,mem_univ _,?_⟩
    simp [labels,ax]

#print axioms labels_gram
end ATG.Slices
