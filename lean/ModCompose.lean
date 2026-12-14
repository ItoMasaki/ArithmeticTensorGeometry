import ModOrder

noncomputable section
namespace ATG.ModOrder
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C : ι → Type}
    [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    {J L : Type} [Fintype J] [Fintype L]

section
variable (B : ι → Type) [∀ i, Fintype (B i)]

omit [Fintype ι] [DecidableEq ι] in
private theorem coord_size (n : ℕ) (i : ι) :
    Fintype.card (Axis B n i) ≤ 2^(Fintype.card (B i)*n) := by
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

omit [DecidableEq ι] in
theorem axis_size (n : ℕ) (i : ι) :
    Fintype.card (Axis B n i) ≤ 2^((∑ j, Fintype.card (B j))*n) :=
  (coord_size B n i).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
    (single_le_sum (f := fun j => Fintype.card (B j)) (fun _ _ => Nat.zero_le _) (mem_univ i))))

theorem key_size (n : ℕ) :
    Fintype.card (Key (Axis B n)) ≤ 2^((∑ i, Fintype.card (B i))*n) := by
  rw [Fintype.card_pi, sum_mul, ← prod_pow_eq_pow_sum]
  exact prod_le_prod' (fun i _ => coord_size B n i)
end

def compose (f : Maps A B J) (g : Maps B C L) : Maps A C (J × L) :=
  fun i p x z => ∑ y : B i, f i p.1 x y * g i p.2 y z

omit [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype L] [∀ i, Fintype (C i)] in
theorem Bounded.compose_maps {a b d : ℕ} {f : Maps A B J} {g : Maps B C L}
    (hf : Bounded a f) (hg : Bounded b g) (size : ∀ i, Fintype.card (B i) ≤ 2^d) :
    Bounded (a+b+d) (compose f g) :=
  fun i p x z => Height.sum (size i) fun y => (hf i p.1 x y).mul (hg i p.2 y z)

theorem run_compose (f : Maps A B J) (g : Maps B C L) (Z : Tensor C) :
    run (compose f g) Z = run f (run g Z) := by
  funext x
  simp only [run, Fintype.sum_prod_type, compose, Fintype.prod_sum, prod_mul_distrib,
    sum_mul, mul_sum, mul_assoc]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := (univ : Finset (Key B)))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem combine_counts {a b r n : ℕ} (ha : a^(2*r) ≤ 2^n) (hb : b^(2*r) ≤ 2^n) :
    (a*b)^r ≤ 2^n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, mul_comm r, mul_pow, sq (2^n)]
  exact Nat.mul_le_mul ha hb

#print axioms axis_size
#print axioms key_size
#print axioms Bounded.compose_maps
#print axioms run_compose
#print axioms combine_counts
end ATG.ModOrder
