import CompareRaw

/-! Products of a fixed alphabet depend only on the multiplicities of
its letters. Expanding over all multiplicity vectors allows an arbitrary
projection to be applied before the site indicators are multiplied. -/

noncomputable section
namespace ATG.Ordinary
open Finset
open scoped Classical

variable {α K L ι : Type} {n : ℕ}

/-- Multiplicity of each letter of a length-`n` word. -/
def code (a : Fin n → α) : α → Fin (n+1) := fun t =>
  ⟨(univ.filter (fun j => a j = t)).card,
    Nat.lt_succ_of_le (by simpa using card_filter_le univ (fun j => a j = t))⟩

def codeValue [Fintype α] [CommMonoid L] (f : α → L) (c : α → Fin (n+1)) : L :=
  ∏ t, f t ^ (c t).val

theorem prod_code [Fintype α] [CommMonoid L] (a : Fin n → α) (f : α → L) :
    (∏ j, f (a j)) = codeValue f (code a) := by
  rw [← Finset.prod_fiberwise' univ a f]
  simp only [codeValue,code,prod_const]

variable [Fintype ι] [DecidableEq ι]

/-- Each tuple of words selects exactly one tuple of codes. No linearity
of the function applied to the product is required. -/
theorem code_expand [Field K] [Field L] {β : ι → Type} [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] (a : ∀ i, Fin n → β i) (f : ∀ i, β i → L) (π : L → K) :
    π (∏ i, ∏ j, f i (a i j)) =
      ∑ c : ((i : ι) → β i → Fin (n+1)),
        π (∏ i, codeValue (f i) (c i)) * ∏ i, (if code (a i) = c i then (1:K) else 0) := by
  rw [sum_eq_single (fun i => code (a i))]
  · simp only [prod_code,if_true,prod_const_one,mul_one]
  · intro c _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm ne)
    have hzero : (∏ j, if code (a j) = c j then (1:K) else 0) = 0 :=
      prod_eq_zero (mem_univ i) (if_neg hi)
    rw [hzero,mul_zero]
  · simp

/-- This counts the entire box of codes, including unused codes. -/
theorem code_card (β : ι → Type) [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (n : ℕ) :
    Fintype.card ((i : ι) → β i → Fin (n+1)) = (n+1)^(∑ i, Fintype.card (β i)) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun,Fintype.card_fin,prod_pow_eq_pow_sum]

#print axioms prod_code
#print axioms code_expand
#print axioms code_card
end ATG.Ordinary
