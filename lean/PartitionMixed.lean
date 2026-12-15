import PartitionResidual
import PartitionSigned
import PartitionSupport

/-! Mixed-error partition lower bounds from a local four-site diagonal.
The height budget belongs to the individual canonical factors. Both
errors apply to the entire sum, before any contraction. -/
namespace ATG.Partition
open ATG.ModOrder ATG.Slices Finset
open scoped Classical

variable {D J : Type} [Fintype D] [Fintype J] {p q h : ℕ}
    {L : J → Finset (Fin 4)}

private theorem pivot_diagonal (U : Finset D) (v : D → ℤ) :
    pivot U v (fun x => if ∀ i, x i = x 3 then 1 else 0) =
      signedDiag (fun a : ↥U => v a.val) := by
  funext x
  have test (z : D) : (∀ i, put z x i = put z x 3) ↔
      z = (x 0).val ∧ ∀ i, x i = x 0 := by
    constructor
    · intro eq
      constructor
      · simpa [put] using (eq 0).trans (eq (Fin.succ 0)).symm
      · intro i
        exact Subtype.ext (by simpa [put] using (eq i.succ).trans (eq (Fin.succ 0)).symm)
    · rintro ⟨rfl,hx⟩ i
      have same (j) : put (x 0).val x j = (x 0).val := by
        cases j using Fin.cases with
        | zero => simp [put]
        | succ j => simp [put,hx j]
      rw [same,same]
  rw [pivot,Fintype.sum_eq_single (x 0).val]
  · simp [test,signedDiag]
  · intro z hz
    simp [test,hz]

/-- Isolating the pivot costs fewer bits than contracting a balanced
factor. The first summand pays only for terms isolating site zero. -/
theorem mixed_diagonal_split {Y : Tensor (fun _ : Fin 4 => D)}
    (dec : BoundedPartition Y L h)
    (acc : Accuracy q (fun x => if ∀ i, x i = x 3 then 1 else 0) Y)
    (size : Fintype.card D ≤ 2^p) (tiny : 4*p < q) :
    Fintype.card D ≤ Fintype.card {j // L j = {0}} * (2*h + p + 1) +
      Fintype.card {j // L j ≠ {0}} * (2*h + 3*p + 1) := by
  obtain ⟨hc,f,g,hf,hg,ht,eq⟩ := dec
  obtain ⟨U,v,small,ann,nz,retained⟩ := ternary_support
    (fun (j : {j // L j = {0}}) z => f j.val (fun _ => z)) h (fun j _ => ht j.val _)
  obtain ⟨M,_,slices,count⟩ := residual_slices f g hc hf hg ht U small size ann
  rw [show q = p + (q-p) by omega,funext eq] at acc
  have close := pivot_accuracy acc size small U
  rw [pivot_diagonal] at close
  have us : Fintype.card ↥U ≤ 2^p := (Fintype.card_subtype_le _).trans size
  have prec : Fintype.card ↥U ^ 3 < 2^(q-p) := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_left us 3) ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have lower := signed_mixed (w := fun a : ↥U => v a.val)
    (fun a => small a.val) (fun a => nz a.val a.property) slices close prec
  have logD := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp size
  have logU := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp us
  have card : Fintype.card {j // L j ≠ {0}} = ∑ i, Fintype.card (M i) := by
    rw [Fintype.card_subtype_compl]
    omega
  rw [card]
  rw [← Fintype.card_coe] at retained
  refine retained.trans ?_
  rw [add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
    (lower.trans (Nat.mul_le_mul_left _ (by omega)))

/-- A diagonal of size at most 2^p is enough. Only the restricted
alphabet size enters the precision requirement. -/
theorem mixed_diagonal_lower {A : Fin 4 → Type} {X Y : Tensor A}
    (e : ∀ i, D → A i) (diag : ∀ x : Fin 4 → D,
      X (fun i => e i (x i)) = if ∀ i, x i = x 3 then 1 else 0)
    (dec : BoundedPartition Y L h) (acc : Accuracy q X Y)
    (size : Fintype.card D ≤ 2^p) (tiny : 4*p < q) :
    Fintype.card D ≤ Fintype.card J * (2*h + 3*p + 1) := by
  have sub := dec.select (B := fun _ => D) e
  have close : Accuracy q (fun x : Fin 4 → D => if ∀ i, x i = x 3 then 1 else 0)
      (fun x => Y (fun i => e i (x i))) := by
    intro x
    dsimp only
    rw [← diag x]
    exact acc _
  refine (mixed_diagonal_split sub close size tiny).trans ?_
  rw [Fintype.card_subtype_compl]
  have le := Fintype.card_subtype_le (fun j => L j = {0})
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (show 2*h+p+1 ≤ 2*h+3*p+1 by omega)) _).trans_eq ?_
  rw [← add_mul,Nat.add_sub_of_le le]

#print axioms mixed_diagonal_split
#print axioms mixed_diagonal_lower
end ATG.Partition
