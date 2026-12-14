import FluxFiber

/-! Flux of a boundary tensor with two terminals and two opposite chambers.
The reading in either chamber can involve any subset of the legs on
either terminal. Both readings must determine the support bijectively. -/
noncomputable section
namespace ATG.Boundary
open Finset

variable {L R : Type}

/-- Restrict an ambient word to the incoming legs at one terminal. -/
def reading (A : L → Type) (read : L → Bool → Bool) (p : Bool) (x : (j : L) → A j) :
    Incoming A read p := fun j => x j.val

variable [Fintype L] [Fintype R] (A : L → Type) (B : R → Type)
    [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

def readingWeight (s : L → Bool → Bool) (p : Bool) : ℝ :=
  ∑ j, if s j p then bits (A j) else 0

/-- Positive chamber minus negative chamber with terminal coordinates u and v. -/
def two_flux (s : L → Bool → Bool) (t : R → Bool → Bool) (u v : ℝ) : ℝ :=
  (u * readingWeight A s true + v * readingWeight B t true) -
  (u * readingWeight A s false + v * readingWeight B t false)

variable [DecidableEq L] [DecidableEq R] [∀ j, Nonempty (A j)] [∀ j, Nonempty (B j)]

theorem readingWeight_eq (s : L → Bool → Bool) (p : Bool) :
    readingWeight A s p = bits (Incoming A s p) := by
  unfold readingWeight Incoming
  rw [← sum_filter,bits_pi]
  exact sum_subtype (p := fun j => s j p = true) _ (by simp) _

private theorem bits_product (P Q : Type) [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q] :
    bits (P × Q) = bits P + bits Q := by
  simp only [bits,Fintype.card_prod,Nat.cast_mul]
  rw [Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),add_div]

/-- The common capacity cancels the choice of coordinate origin.
No bound on rank, price, or individual leg dimensions is assumed. -/
theorem two_flux_eq (s : L → Bool → Bool) (t : R → Bool → Bool)
    (M : Matrix ((j : L) → A j) ((j : R) → B j) ℤ)
    (ab : Function.Bijective
      (fun p : {p : ((j : L) → A j) × ((j : R) → B j) // M p.1 p.2 ≠ 0} =>
        (reading A s true p.val.1,reading B t true p.val.2)))
    (cd : Function.Bijective
      (fun p : {p : ((j : L) → A j) × ((j : R) → B j) // M p.1 p.2 ≠ 0} =>
        (reading A s false p.val.1,reading B t false p.val.2))) (u v : ℝ) :
    two_flux A B s t u v = (u-v)*(bits (Incoming A s true) - bits (Incoming A s false)) := by
  have eq : bits (Incoming A s true × Incoming B t true) =
      bits (Incoming A s false × Incoming B t false) := by
    unfold bits
    rw [Fintype.card_congr ((Equiv.ofBijective _ ab).symm.trans (Equiv.ofBijective _ cd))]
  rw [bits_product,bits_product] at eq
  simp only [two_flux,readingWeight_eq]
  linarith only [congrArg (fun w => v*w) eq]

#print axioms readingWeight_eq
#print axioms two_flux_eq
end ATG.Boundary
