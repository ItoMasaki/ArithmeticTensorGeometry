import SmallIntegral

/-! Extend small annihilators by zero on unused coordinates. The
product contraction then sums exactly over the selected input keys. -/
noncomputable section
namespace ATG.Slices
open ATG.ModOrder Finset

variable {D E J : Type}

def extendZero (e : D ↪ E) (v : D → ℤ) : E → ℤ :=
  Function.extend e v 0

theorem extendZero_apply (e : D ↪ E) (v : D → ℤ) (a : D) :
    extendZero e v (e a) = v a :=
  e.injective.extend_apply v 0 a

theorem extendZero_outside (e : D ↪ E) (v : D → ℤ) (b : E) (hb : b ∉ Set.range e) :
    extendZero e v b = 0 :=
  Function.extend_apply' v (0 : E → ℤ) b hb

theorem extend_ternary (e : D ↪ E) {v : D → ℤ} (hv : Ternary v) :
    Ternary (extendZero e v) := by
  intro b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a,rfl⟩ := hb
    rw [extendZero_apply]
    exact hv a
  · simp [extendZero_outside e v b hb]

theorem extend_annihilates [Fintype D] [Fintype E] (e : D ↪ E) (f : J → E → ℚ)
    {v : D → ℤ} (hv : Annihilates (fun j a => f j (e a)) v) :
    Annihilates f (extendZero e v) := by
  intro j
  refine Eq.trans ?_ (hv j)
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro b hb
    simp [extendZero_outside e v b hb]
  · intro a
    rw [extendZero_apply]

theorem intContract_extend {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] (e : ∀ i, A i ↪ B i)
    (X : Tensor B) (v : ∀ i, A i → ℤ) :
    intContract X (fun i => extendZero (e i) (v i)) =
      intContract (fun x : Key A => X (fun i => e i (x i))) v := by
  let lift (x : Key A) : Key B := fun i => e i (x i)
  have inj : Function.Injective lift :=
    fun _ _ h => funext fun i => (e i).injective (congrFun h i)
  symm
  unfold intContract contract
  apply Fintype.sum_of_injective lift inj
  · intro y hy
    have missing : ∃ i, y i ∉ Set.range (e i) := by
      by_contra! all
      choose x hx using all
      exact hy ⟨x, funext hx⟩
    obtain ⟨i,hi⟩ := missing
    rw [prod_eq_zero (mem_univ i) (by simp [extendZero_outside (e i) (v i) (y i) hi]),
      zero_mul]
  · intro x
    simp only [lift,extendZero_apply]

#print axioms extend_ternary
#print axioms extend_annihilates
#print axioms intContract_extend
end ATG.Slices
