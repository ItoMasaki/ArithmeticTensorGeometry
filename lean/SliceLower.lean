import SliceLoss

/-! Mixed directions are allowed. At each site project onto the span
of its one-variable factors, then bound the mass covered by these spans. -/
namespace ATG.Slices
open ATG.ModOrder Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
  {X : Key A → ℝ}

/-- A trace budget for any family of projections whose common kernel is
orthogonal to the tensor. The projection dimensions can be different. -/
theorem weighted_cover (hX : Isotropic X) (pos : 0 < mass X)
    (P : ∀ i, Matrix (A i) (A i) ℝ)
    (symm : ∀ i a b, P i a b = P i b a)
    (idem : ∀ i a b, (∑ c, P i a c * P i c b) = P i a b)
    (covered : ∀ Z : Key A → ℝ, (∀ i, act i (P i) Z = 0) → pairing Z X = 0) :
    1 ≤ ∑ i, (∑ a, P i a a) / (Fintype.card (A i) : ℝ) := by
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one, mul_sum]
  refine (projection_cover P symm idem univ X
    (fun Z hZ => covered Z fun i => hZ i (mem_univ i))).trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  rw [mass_act P symm idem, gram_mass hX]
  ring

omit [Fintype ι] in
private theorem fixed_term (i : ι) (P : Matrix (A i) (A i) ℝ)
    (f : A i → ℝ) (g : Key A → ℝ) (hf : ∀ a, (∑ c, P a c * f c) = f a)
    (hg : ∀ x c, g (Function.update x i c) = g x) :
    act i P (fun x => f (x i) * g x) = fun x => f (x i) * g x := by
  funext x
  simp only [act, Function.update_self, hg, ← mul_assoc, ← sum_mul, hf]

/-- Exact slice decompositions of a nonzero tensor with isotropic
one-site flattenings must pay at least one unit in total. -/
theorem weighted_lower (hX : Isotropic X) (pos : 0 < mass X)
    {J : ι → Type} [∀ i, Fintype (J i)] (h : HasSlices X J) :
    1 ≤ ∑ i, (Fintype.card (J i) : ℝ) / (Fintype.card (A i) : ℝ) := by
  obtain ⟨f,g,hg,eq⟩ := h
  choose P symm idem hf tr using fun i => projector (f i)
  refine (weighted_cover hX pos P symm idem ?_).trans
    (sum_le_sum fun i _ => div_le_div_of_nonneg_right (tr i) (by positivity))
  intro Z hZ
  simp only [pairing, eq, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  let V : Key A → ℝ := fun x => f i j (x i) * g i j x
  have hV : act i (P i) V = V := fixed_term i (P i) (f i j) (g i j) (hf i j) (hg i j)
  change pairing Z V = 0
  rw [← hV, act_adjoint i (symm i), hZ]
  simp [pairing]

#print axioms weighted_cover
#print axioms weighted_lower
end ATG.Slices
