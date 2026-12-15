import PartitionPivot
import PartitionBounded
import MixedLower

/-! Six of the seven cut directions become slices under the first
contraction. Only a balanced term sums its bounded factor. Group the
remaining terms by the new isolated site, preserving the full count. -/
noncomputable section
namespace ATG.Partition
open ATG.ModOrder ATG.Slices Finset
open scoped Classical

variable {D : Type} [Fintype D] {U : Finset D} {v : D → ℤ}
    {h p : ℕ} {L : Finset (Fin 4)} {f g : Tensor (fun _ : Fin 4 => D)}

private theorem pivot_zero (hf : Reads (A := fun _ => D) {0} f)
    (hg : Reads (A := fun _ => D) {0}ᶜ g)
    (ann : ∑ z, (v z : ℚ) * f (fun _ => z) = 0) (x : Fin 3 → ↥U) :
    pivot U v (fun y => f y * g y) x = 0 := by
  have F (z : D) : f (put z x) = f (fun _ => z) := by
    apply hf
    intro i hi
    rw [mem_singleton.mp hi]
    simp [put]
  have G (z : D) : g (put z x) = g (put (x 0).val x) := by
    apply hg
    intro i hi
    cases i using Fin.cases with
    | zero => simp at hi
    | succ i => simp [put]
  simp only [pivot,F,G,← mul_assoc,← sum_mul,ann,zero_mul]

private theorem residual_cut (hc : L ∈ cuts) (ne : L ≠ {0}) :
    ∃ i : Fin 3, L = {i.succ} ∨ L = {0,i.succ} := by
  revert L
  decide

private theorem pivot_slice (hc : L ∈ cuts) (ne : L ≠ {0}) (U : Finset D)
    (small : Ternary v) (size : Fintype.card D ≤ 2^p)
    (hf : Reads (A := fun _ => D) L f) (hg : Reads (A := fun _ => D) Lᶜ g)
    (ht : ∀ x, Height h (f x)) :
    ∃ (i : Fin 3) (F : ↥U → ℚ) (G : (Fin 3 → ↥U) → ℚ),
      (∀ a, Height (h+p) (F a)) ∧ (∀ x c, G (Function.update x i c) = G x) ∧
      ∀ x, pivot U v (fun y => f y * g y) x = F (x i) * G x := by
  obtain ⟨i,hi⟩ := residual_cut hc ne
  have keeps (x : Fin 3 → ↥U) (c : ↥U) (z : D) :
      g (put z (Function.update x i c)) = g (put z x) := by
    apply hg
    intro k hk
    cases k using Fin.cases with
    | zero => simp [put]
    | succ k =>
      have diff : k ≠ i := by
        rintro rfl
        rcases hi with rfl | rfl <;> simp at hk
      simp [put,diff]
  rcases hi with rfl | rfl
  · refine ⟨i,fun a => f (fun _ => a.val),pivot U v g,
      fun a => (ht _).mono (Nat.le_add_right _ _),?_,?_⟩
    · intro x c
      simp only [pivot,keeps]
    · intro x
      have F (z : D) : f (put z x) = f (fun _ => (x i).val) := by
        apply hf
        intro k hk
        rw [mem_singleton.mp hk]
        simp [put]
      rw [pivot,pivot,mul_sum]
      exact sum_congr rfl fun z _ => by rw [F,mul_left_comm]
  · have G (z w : D) (x : Fin 3 → ↥U) : g (put z x) = g (put w x) := by
      apply hg
      intro k hk
      cases k using Fin.cases with
      | zero => simp at hk
      | succ k => simp [put]
    refine ⟨i,fun a => pivot U v f (fun _ => a),fun x => g (put (x 0).val x),?_,?_,?_⟩
    · intro a
      apply Height.sum size
      intro z
      simpa only [zero_add] using (small.height z).mul (ht (put z (fun _ => a)))
    · intro x c
      dsimp only
      rw [keeps]
      exact G _ _ _
    · intro x
      have F (z : D) : f (put z x) = f (put z (fun _ => x i)) := by
        apply hf
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · simp [put]
        · rw [mem_singleton.mp hk]
          simp [put]
      simp only [pivot,sum_mul]
      exact sum_congr rfl fun z _ => by rw [F,G z (x 0).val,mul_assoc]

/-- Remove exactly the terms isolating zero and form a three-site
decomposition with one slice for each of the remaining terms. -/
theorem residual_slices {J : Type} [Fintype J] {L : J → Finset (Fin 4)}
    (f g : J → Tensor (fun _ : Fin 4 => D)) (hc : ∀ j, L j ∈ cuts)
    (hf : ∀ j, Reads (A := fun _ => D) (L j) (f j))
    (hg : ∀ j, Reads (A := fun _ => D) (L j)ᶜ (g j))
    (ht : ∀ j x, Height h (f j x)) (U : Finset D)
    (small : Ternary v) (size : Fintype.card D ≤ 2^p)
    (ann : Annihilates (fun (j : {j // L j = {0}}) z => f j.val (fun _ => z)) v) :
    ∃ (M : Fin 3 → Type) (_ : ∀ i, Fintype (M i)),
      BoundedSlices (pivot U v (fun y => ∑ j, f j y * g j y)) M (fun _ => h+p) ∧
      (∑ i, Fintype.card (M i)) + Fintype.card {j // L j = {0}} = Fintype.card J := by
  let keep := fun j => L j ≠ {0}
  choose i F G height indep eq using fun j : {j // keep j} =>
    pivot_slice (hc j.val) j.property U small size (hf _) (hg _) (ht _)
  let M := fun k => {j // i j = k}
  refine ⟨M,fun _ => inferInstance,⟨fun _ a => F a.val,fun _ a => G a.val,
    fun _ a => height a.val,?_,?_⟩,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact indep j
  · intro x
    let term (j : J) := pivot U v (fun y => f j y * g j y) x
    have van : (∑ j : {j // L j = {0}}, term j.val) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      exact pivot_zero (by simpa only [j.property] using hf j.val)
        (by simpa only [j.property] using hg j.val) (ann j) x
    calc
      _ = ∑ j, term j := by
        simp only [term,pivot,mul_sum]
        rw [sum_comm]
      _ = ∑ j : {j // keep j}, term j.val := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun j => L j = {0}) term,van,zero_add]
      _ = _ := by
        rw [← Fintype.sum_fiberwise i (fun j => term j.val)]
        refine sum_congr rfl fun k _ => sum_congr rfl ?_
        rintro ⟨j,rfl⟩ _
        exact eq j x
  · have card : (∑ k, Fintype.card (M k)) = Fintype.card {j // keep j} := by
      simpa [M] using Fintype.sum_fiberwise i (fun _ => (1 : ℕ))
    rw [card,Fintype.card_subtype_compl]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le _)

#print axioms residual_slices
end ATG.Partition
