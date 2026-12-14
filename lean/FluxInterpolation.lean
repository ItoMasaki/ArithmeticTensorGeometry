import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite cost estimates for the endpoint interpolation construction.
The local estimates apply after a choice of exterior-algebra branches.
No independence of endpoint choices is required. -/
noncomputable section
namespace ATG.Flux
open Finset

variable {E I : Type} [Fintype E] [Fintype I]

/-- At the left endpoint there are two branches. The first adds at most
the interval width to the second. The right endpoint needs no such slack. -/
def endpointCost (t l r : ℝ) (right : Bool) : ℝ :=
  if right then (1-t)*r else -t*r + (r-l)

theorem branch_cost {t l r : ℝ} (hlr : l ≤ r) :
    max (-l+(1-t)*r) (-t*r) = endpointCost t l r false ∧
    (1-t)*r = endpointCost t l r true := by
  simp only [endpointCost, Bool.false_eq_true, if_false, if_true]
  rw [max_eq_left (by linarith)]
  exact ⟨by ring, trivial⟩

private theorem endpoint_mean (p : E → ℝ) (right : E → Bool) (t l r : ℝ)
    (mass : ∑ e, p e = 1) (marginal : ∑ e, p e * (if right e then 1 else 0) = t) :
    ∑ e, p e * endpointCost t l r (right e) = (1-t)*(r-l) := by
  have h (e : E) : p e * endpointCost t l r (right e) =
      p e*(-t*r+(r-l)) + p e*(if right e then 1 else 0)*l := by
    unfold endpointCost
    cases right e <;> simp
    ring
  simp_rw [h]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, mass, marginal]
  ring

private theorem choice_le (p f : E → ℝ) (hp : ∀ e, 0 ≤ p e)
    (mass : ∑ e, p e = 1) : ∃ e, 0 < p e ∧ f e ≤ ∑ j, p j * f j := by
  let a := ∑ j, p j * f j
  obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero (mass.trans_ne one_ne_zero)
  by_contra! bad
  have lt (e : E) (h : 0 < p e) : p e * a < p e * f e :=
    mul_lt_mul_of_pos_left (bad e h) h
  have h : ∑ e, p e * a < ∑ e, p e * f e := by
    apply sum_lt_sum _ ⟨i,hi,lt i (lt_of_le_of_ne (hp i) (Ne.symm ne))⟩
    intro e _
    rcases (hp e).eq_or_lt with h|h
    · simp [← h]
    exact (lt e h).le
  rw [← sum_mul, mass, one_mul] at h
  exact (lt_irrefl a) h

/-- At least one joint placement in the support of the endpoint law
pays at most the mean starting cost plus the expected interval slack.
Lengths scale the one-dimensional bounds. Extra covers split costs. -/
theorem endpoint_selection (p c : E → ℝ) (right : I → E → Bool)
    (t l r length extra : I → ℝ) (move : I → E → ℝ)
    (hp : ∀ e, 0 ≤ p e) (mass : ∑ e, p e = 1)
    (marginal : ∀ i, ∑ e, p e * (if right i e then 1 else 0) = t i)
    (local_cost : ∀ i e, 0 < p e → move i e ≤
      length i * endpointCost (t i) (l i) (r i) (right i e) + extra i) :
    ∃ e, 0 < p e ∧ c e + ∑ i, move i e ≤
      ∑ j, p j * c j + ∑ i, length i * ((1-t i)*(r i-l i)) + ∑ i, extra i := by
  obtain ⟨e,he,h⟩ := choice_le p (fun e => c e + ∑ i, move i e) hp mass
  refine ⟨e,he,h.trans ?_⟩
  simp only [mul_add, sum_add_distrib, mul_sum]
  conv_rhs => rw [add_assoc, ← sum_add_distrib]
  rw [sum_comm (s := univ) (t := univ)
    (f := fun j i => p j * move i j)]
  apply add_le_add le_rfl
  refine sum_le_sum fun i _ => ?_
  let u := fun j => endpointCost (t i) (l i) (r i) (right i j)
  have h' (j : E) : p j * move i j ≤ length i * (p j * u j) + p j * extra i := by
    rcases (hp j).eq_or_lt with hj|hj
    · simp [← hj]
    exact (mul_le_mul_of_nonneg_left (local_cost i j hj) hj.le).trans_eq
      (by unfold u; ring)
  apply (sum_le_sum (fun j _ => h' j)).trans_eq
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, mass, one_mul]
  unfold u
  rw [endpoint_mean p (right i) _ _ _ mass (marginal i)]

#print axioms endpoint_selection

/-- For each requested tolerance first fix the bisection depth, then
the block length, and finally take all scales N ≥ h. The summation
over branches is covered by the term proportional to s+1. -/
theorem interpolation_overhead {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ s h : ℕ, 0 < h ∧ ∀ N : ℕ, h ≤ N →
      C*((N:ℝ)/h+1)*(2*h/(2:ℝ)^s + (s:ℝ)+1) ≤ ε*N := by
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (8*C/ε) (by norm_num : (1:ℝ) < 2)
  obtain ⟨h,hh⟩ := exists_nat_gt (4*C*(s+1:ℝ)/ε)
  have hp : (0:ℝ) < h := lt_of_le_of_lt (by positivity) hh
  refine ⟨s,h,by exact_mod_cast hp,?_⟩
  intro N hN
  have hN' : (h:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : (N:ℝ)/h+1 ≤ 2*N/h := by
    linarith [((one_le_div hp).mpr hN'), show 2*(N:ℝ)/h = 2*(N/h) by ring]
  have h₂ : 2*C*(2*h/(2:ℝ)^s + (s:ℝ)+1) ≤ ε*h := by
    have h₃ := (div_lt_iff₀ he).mp hs
    have h₄ := (div_lt_iff₀ he).mp hh
    have h₅ : 4*C*h/(2:ℝ)^s ≤ ε*h/2 := by
      rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^s)]
      linarith only [mul_le_mul_of_nonneg_right h₃.le hp.le]
    linarith only [h₄, h₅, show 2*C*(2*h/(2:ℝ)^s) = 4*C*h/2^s by ring]
  have h₆ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) N)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hc)
    (by positivity : 0 ≤ 2*h/(2:ℝ)^s + (s:ℝ)+1)).trans
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith only [h₆]

#print axioms interpolation_overhead

/-- If every interval has width at most W, only the total moving
length and local error sum are needed. Coordinates may be repeated
when several blocks use the same endpoint. -/
theorem selection_at_width (p c : E → ℝ) (right : I → E → Bool)
    (t l r length extra : I → ℝ) (move : I → E → ℝ) (W : ℝ)
    (hp : ∀ e, 0 ≤ p e) (mass : ∑ e, p e = 1)
    (marginal : ∀ i, ∑ e, p e * (if right i e then 1 else 0) = t i)
    (local_cost : ∀ i e, 0 < p e → move i e ≤
      length i * endpointCost (t i) (l i) (r i) (right i e) + extra i)
    (hl : ∀ i, 0 ≤ length i) (width : ∀ i, 0 ≤ r i-l i ∧ r i-l i ≤ W) :
    ∃ e, 0 < p e ∧ c e + ∑ i, move i e ≤
      ∑ j, p j * c j + (∑ i, length i) * W + ∑ i, extra i := by
  obtain ⟨e,he,h⟩ := endpoint_selection p c right t l r length extra move hp mass marginal local_cost
  refine ⟨e,he,h.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)⟩
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have ht : 0 ≤ t i := by
    rw [← marginal i]
    apply sum_nonneg
    intro j _
    split <;> simp [hp]
  apply mul_le_mul_of_nonneg_left _ (hl i)
  linarith only [mul_nonneg ht (width i).1, (width i).2]

#print axioms selection_at_width
end ATG.Flux
