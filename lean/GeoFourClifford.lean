import ModHeight

/-! Two different balanced cuts can jointly represent a product of two
diagonal tensors. The signs below are the standard Clifford action on
bitstrings. Each summand of the anticommutator uses one intermediate
bitstring and only coefficients of height zero. -/
namespace ATG.Geo.Clifford
open ATG.ModOrder Finset

abbrev State (d : ℕ) := Fin d → Bool

variable {d : ℕ}

def flip (i : Fin d) (k : State d) : State d :=
  fun a => if a = i then !(k a) else k a

def sign (i : Fin d) (k : State d) : ℚ :=
  ∏ a, if a < i ∧ k a then (-1 : ℚ) else 1

def gamma (i : Fin d) (k l : State d) : ℚ :=
  if l = flip i k then sign i k else 0

theorem gamma_height (i : Fin d) (k l : State d) : Height 0 (gamma i k l) := by
  unfold gamma
  split
  · unfold sign
    rw [← Nat.mul_zero (Fintype.card (Fin d))]
    apply Height.prod
    intro a
    split
    · exact ⟨by norm_num,-1,by norm_num⟩
    · exact Height.one _
  · exact Height.zero _

private theorem flip_twice (i : Fin d) (k : State d) : flip i (flip i k) = k := by
  funext a
  by_cases ha : a = i <;> simp [flip,ha]

private theorem flip_comm (i j : Fin d) (k : State d) :
    flip i (flip j k) = flip j (flip i k) := by
  funext a
  simp only [flip]
  split_ifs <;> rfl

private theorem sign_sq (i : Fin d) (k : State d) : sign i k * sign i k = 1 := by
  rw [sign,← prod_mul_distrib]
  refine prod_eq_one fun a _ => ?_
  split <;> norm_num

private theorem sign_flip (i j : Fin d) (k : State d) :
    sign j (flip i k) = (if i < j then -1 else 1) * sign j k := by
  unfold sign
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ (mem_univ i),← mul_assoc]
  apply congrArg₂ (· * ·)
  · by_cases h : i < j <;> cases e : k i <;> simp [flip,e,h]
  · refine prod_congr rfl fun a ha => ?_
    simp only [flip,if_neg (mem_erase.mp ha).1]

private theorem entry (i j : Fin d) (k l : State d) :
    ∑ z, gamma i k z * gamma j z l =
      if l = flip j (flip i k) then sign i k * sign j (flip i k) else 0 := by
  rw [sum_eq_single (flip i k)]
  · simp [gamma,mul_ite]
  · exact fun z _ ne => by simp [gamma,ne]
  · simp

/-- The first product uses the split (i,k) | (j,l), and the second
uses (j,k) | (i,l). The sum transmits i to j and k to l. -/
theorem crossing (i j : Fin d) (k l : State d) :
    (∑ z, gamma i k z * gamma j z l) + (∑ z, gamma j k z * gamma i z l) =
      if i = j ∧ k = l then (2:ℚ) else 0 := by
  rw [entry,entry,sign_flip,sign_flip,flip_comm i j]
  rcases lt_trichotomy i j with h|h|h
  · simp only [if_pos h,if_neg (not_lt_of_ge h.le),h.ne,false_and,if_false]
    split <;> ring
  · subst j
    rw [flip_twice]
    by_cases eq : k = l <;> simp [eq,Ne.symm,sign_sq]
    norm_num
  · simp only [if_pos h,if_neg (not_lt_of_ge h.le),h.ne',false_and,if_false]
    split <;> ring

#print axioms gamma_height
#print axioms crossing
end ATG.Geo.Clifford
