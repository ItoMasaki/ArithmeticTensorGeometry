import Propagation

/-! Signed contraction of any number of auxiliary tensor legs.
An arbitrary word chosen from the first terminal determines a correcting
sign. All signs are integral, and averaging over the same draw on every
entry preserves squared Frobenius norm. -/
noncomputable section
namespace ATG.Slice
open Finset ATG.Signed ATG.Dyadic

variable {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
  {D : ι → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

def char (s : Draw D) (v : Word D) : ℤ :=
  ∏ j, if s.2 j (v j) then -1 else 1

def reduce (w : X → Word D) (s : Draw D) (A : Matrix (X × Y) (Word D) ℝ) : Matrix X Y ℝ :=
  Matrix.of fun x y => (char s (w x) : ℝ) * ∑ v, (char s v : ℝ) * A (x,y) v

omit [DecidableEq ι] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] in
theorem char_sq (s : Draw D) (v : Word D) : (char s v)^2 = 1 := by
  rw [char, ← prod_pow]
  apply prod_eq_one
  intro j _
  split <;> norm_num

omit [DecidableEq ι] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] in
theorem char_real (s : Draw D) (v : Word D) : (char s v : ℝ) = sign s v := by
  simp [char,sign]

theorem orthogonal (u v : Word D) :
    (∑ s : Draw D, sign s u * sign s v) =
      if u = v then (Fintype.card (Draw D) : ℝ) else 0 := by
  by_cases huv : u = v
  · subst v
    simp [← sq,sign_sq]
  · rw [if_neg huv]
    simpa [twist] using off_diag (Matrix.of (fun (_ : Unit) (_ : Word D) => (1:ℝ))) u v huv

private theorem one_entry (a : Word D → ℝ) :
    (∑ s : Draw D, (∑ v, sign s v * a v)^2) =
      (Fintype.card (Draw D) : ℝ) * ∑ v, (a v)^2 := by
  have expand (s : Draw D) :
      (∑ v, sign s v * a v)^2 = ∑ u, ∑ v, (sign s u * sign s v) * (a u * a v) := by
    rw [sq,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by ring
  simp_rw [expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul, orthogonal]
  simp [ite_mul,sq]

theorem signed_energy (w : X → Word D) (A : Matrix (X × Y) (Word D) ℝ) :
    (∑ s : Draw D, energy (reduce w s A)) = (Fintype.card (Draw D) : ℝ) * energy A := by
  unfold energy
  rw [sum_comm]
  conv_rhs => rw [sum_comm, Fintype.sum_prod_type, sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [reduce, Matrix.of_apply, char_real,mul_pow,sign_sq,one_mul]
  exact one_entry (fun v => A (x,y) v)

theorem good (w : X → Word D) (A : Matrix (X × Y) (Word D) ℝ) :
    ∃ s : Draw D, energy (reduce w s A) ≤ energy A := by
  by_contra! bad
  have lt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
    (fun s _ => bad s)
  rw [signed_energy,sum_const,card_univ,nsmul_eq_mul] at lt
  exact (lt_irrefl _ lt)

#print axioms char_sq
#print axioms signed_energy
#print axioms good
end ATG.Slice
