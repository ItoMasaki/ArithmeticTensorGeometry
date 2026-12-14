import LiftRadixTheorem

/-! Expand P before Z. A signed Euclidean quotient at the last place
can be arbitrarily large, but can never reach a retained branch. -/
noncomputable section
namespace ATG.Radix
open Finset

variable {D M q : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem integerDigits (hd : 2 ≤ D) (M : ℕ) (z : ℤ) :
    ∃ a : Fin (M+1) → ℤ, (∀ j, j.val < M → |a j| ≤ D) ∧
      z = ∑ j, (D : ℤ)^j.val * a j := by
  induction M generalizing z with
  | zero => exact ⟨fun _ => z,by simp,by simp⟩
  | succ M ih =>
    obtain ⟨a,ha,eq⟩ := ih (z/D)
    refine ⟨Fin.cons (z%D) a,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        intro _
        have pos : (0 : ℤ) < D := by omega
        simpa [abs_of_nonneg (Int.emod_nonneg z pos.ne')] using (Int.emod_lt_of_pos z pos).le
      | succ k => simpa using ha k
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
      calc
        z = z % D + D * (z / D) := (Int.emod_add_ediv z D).symm
        _ = _ := by
          rw [eq,mul_sum]
          exact congrArg (_ + ·) (sum_congr rfl fun j _ => by rw [pow_succ',mul_assoc])

def place (q : ℕ) (j : Fin (M+2)) : ℕ := if j.val = 0 then 0 else q+(j.val-1)

def coeff (Z : ℤ) (a : Fin (M+1) → ℤ) : Fin (M+2) → ℤ := Fin.cons Z a

def activePos (p : I → Fin (M+2)) := univ.filter (fun i => (p i).val ≠ 0)
def degree (q : ℕ) (p : I → Fin (M+2)) := ∑ i, place q (p i)

theorem highExpand (hd : 2 ≤ D) (M q : ℕ) (Z P : I → ℤ) :
    ∃ a : I → Fin (M+1) → ℤ, (∀ i j, j.val < M → |a i j| ≤ D) ∧
      (∏ i, (Z i + (D : ℤ)^q * P i)) =
      ∑ p : I → Fin (M+2), (D : ℤ)^degree q p *
        ((∏ i ∈ activePos p, coeff (Z i) (a i) (p i)) * ∏ i ∈ (activePos p)ᶜ, Z i) := by
  choose a ha eq using fun i => integerDigits hd M (P i)
  refine ⟨a,ha,?_⟩
  have entry (i : I) : Z i + (D : ℤ)^q * P i =
      ∑ j, (D : ℤ)^place q j * coeff (Z i) (a i) j := by
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [eq i,mul_sum]
    simp [place,coeff,pow_add,mul_assoc]
  simp only [entry]
  rw [prod_univ_sum (κ := fun _ => Fin (M+2)) (fun _ => univ)
    (fun i j => (D : ℤ)^place q j * coeff (Z i) (a i) j),Fintype.piFinset_univ]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,← prod_mul_prod_compl (activePos p)
    (fun i => coeff (Z i) (a i) (p i))]
  have zero (i : I) (hi : i ∈ (activePos p)ᶜ) : p i = 0 := by
    apply Fin.ext
    simpa [activePos] using hi
  exact congrArg (_ * ·) (congrArg (_ * ·)
    (prod_congr rfl fun i hi => by simp [zero i hi,coeff]))

omit [DecidableEq I] in
theorem highBounds (p : I → Fin (M+2)) (Z : I → ℤ) (a : I → Fin (M+1) → ℤ)
    (ha : ∀ i j, j.val < M → |a i j| ≤ D) (live : degree q p < M) :
    (activePos p).card * q ≤ degree q p ∧
    |∏ i ∈ activePos p, coeff (Z i) (a i) (p i)| ≤ (D : ℤ)^(activePos p).card := by
  constructor
  · rw [← smul_eq_mul,← sum_const]
    refine (sum_le_sum (g := fun i => place q (p i)) fun i hi => ?_).trans
      (sum_le_sum_of_subset (subset_univ _))
    simp [place,(mem_filter.mp hi).2]
  · rw [abs_prod,← prod_const]
    refine prod_le_prod (fun _ _ => abs_nonneg _) fun i hi => ?_
    have h := (single_le_sum (f := fun j => place q (p j)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans_lt live
    have hn := (mem_filter.mp hi).2
    generalize p i = j at hn h ⊢
    cases j using Fin.cases with
    | zero => simp at hn
    | succ j =>
      simp [place] at h
      simpa [coeff] using ha i j (by omega)

#print axioms highExpand
#print axioms highBounds
end ATG.Radix
