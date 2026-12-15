import MixedContract
import SmallSurvival

/-! A finite mixed-error lower bound. Only the one-variable side of
each slice needs a height bound. The directions can be mixed freely. -/
namespace ATG.Slices
open ATG.ModOrder Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B J : ι → Type}
  [∀ i, Fintype (J i)] {h : ι → ℕ} {X Y : Tensor A} {q : ℕ}

/-- A decomposition with a separate height budget at each site. -/
def BoundedSlices (Y : Tensor A) (J : ι → Type) [∀ i, Fintype (J i)] (h : ι → ℕ) : Prop :=
  ∃ (f : (i : ι) → J i → A i → ℚ) (g : (i : ι) → J i → Key A → ℚ),
    (∀ i j a, Height (h i) (f i j a)) ∧
    (∀ i j x c, g i j (Function.update x i c) = g i j x) ∧
      ∀ x, Y x = ∑ i, ∑ j, f i j (x i) * g i j x

theorem BoundedSlices.select (dec : BoundedSlices Y J h) (e : ∀ i, B i → A i) :
    BoundedSlices (fun x : Key B => Y (fun i => e i (x i))) J h := by
  obtain ⟨f,g,hf,hg,eq⟩ := dec
  let lift (x : Key B) : Key A := fun i => e i (x i)
  refine ⟨fun i j b => f i j (e i b),fun i j x => g i j (lift x),
    fun i j b => hf i j (e i b),?_,fun x => eq (lift x)⟩
  intro i j x c
  have upd : lift (Function.update x i c) = Function.update (lift x) i (e i c) := by
    funext k
    by_cases hk : k = i
    · subst k; simp [lift]
    · simp [lift,hk]
  exact (congrArg (g i j) upd).trans (hg i j (lift x) (e i c))

variable [∀ i, Fintype (A i)]

/-- The two errors are contracted only after the complete sum of
slices has been annihilated. No error bound on individual terms is needed. -/
theorem mixed_lower (iso : Isotropic (fun x => (X x : ℝ)))
    (pos : 0 < mass (fun x => (X x : ℝ))) (hx : ∀ x, Height 0 (X x))
    (dec : BoundedSlices Y J h) (acc : Accuracy q X Y)
    (tiny : Fintype.card (Key A) < 2^q) :
    1 ≤ normalizedLoss (fun i => Fintype.card (A i)) (fun i => Fintype.card (J i)) h := by
  by_contra! loss
  obtain ⟨f,g,hf,hg,eq⟩ := dec
  obtain ⟨v,small,ann,nz⟩ := survives_height iso pos f h hf loss
  obtain ⟨k,hk,bd⟩ := intContract_bound hx small
  have zero := intContract_cancel f g hg eq ann
  have vanish := contract_obstruction acc tiny v small zero k hk bd
  exact nz (hk.trans (by simp [vanish]))

omit [DecidableEq ι] in
/-- The simpler bit bound follows from the minimum used in normalizedLoss. -/
theorem mixed_bits (d r h : ι → ℕ) (lower : 1 ≤ normalizedLoss d r h) :
    1 ≤ ∑ i, (↑(r i * (2*h i + Nat.clog 2 (d i) + 1) : ℕ) : ℝ) / d i := by
  refine lower.trans (sum_le_sum fun i _ => ?_)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (codimBound_le _ _ _)) (Nat.cast_nonneg _)

#print axioms BoundedSlices.select
#print axioms mixed_lower
#print axioms mixed_bits
end ATG.Slices
