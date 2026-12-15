import SmallBasis
import SmallIntegral
import Mathlib.Data.Matrix.Rank

/-! A basis of small annihilators at each site suffices to test the rank
of every matrix of product contractions across a fixed cut. -/
namespace ATG.Geo
open ATG.Slices ATG.ModOrder Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

private theorem contract_expand (X : Key A → ℝ)
    (u : ∀ i, A i → ℝ) (w : ∀ i, B i → A i → ℝ) (c : ∀ i, B i → ℝ)
    (exp : ∀ i a, (∑ j, c i j * w i j a) = u i a) :
    contract X u = ∑ p : Key B, (∏ i, c i (p i)) * contract X (fun i => w i (p i)) := by
  simp only [contract,← exp,Fintype.prod_sum,prod_mul_distrib,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

private theorem contract_mix_left (X : Key A → ℝ) (L : Finset ι)
    (u : ∀ i, A i → ℝ) (w : ∀ i, B i → A i → ℝ) (c : ∀ i, B i → ℝ)
    (exp : ∀ i a, (∑ j, c i j * w i j a) = u i a) (z : Key B) :
    ∃ l : Key B → ℝ, ∀ y : ∀ i, A i → ℝ,
      contract X (mix (A := fun i => A i → ℝ) L u y) =
      ∑ p, l p * contract X (mix (A := fun i => A i → ℝ) L (fun i => w i (p i)) y) := by
  let d : ∀ i, B i → ℝ := fun i j => if i ∈ L then c i j else if j = z i then 1 else 0
  refine ⟨fun p => ∏ i, d i (p i),fun y => ?_⟩
  apply contract_expand X _ (fun i j => if i ∈ L then w i j else y i) d
  intro i a
  by_cases hi : i ∈ L <;> simp [d,hi,mix,exp]

private theorem contract_rank {D : Type} [Fintype D] (X : Key A → ℝ) (L : Finset ι)
    (u : D → ∀ i, A i → ℝ) (w : ∀ i, B i → A i → ℝ) (c : D → ∀ i, B i → ℝ)
    (exp : ∀ a i x, (∑ j, c a i j * w i j x) = u a i x) :
    (Matrix.of fun a b => contract X (mix (A := fun i => A i → ℝ) L (u a) (u b))).rank ≤
      (Matrix.of fun p q : Key B => contract X (mix (A := fun i => A i → ℝ)
        L (fun i => w i (p i)) (fun i => w i (q i)))).rank := by
  let C (a b : ∀ i, A i → ℝ) := contract X (mix (A := fun i => A i → ℝ) L a b)
  let v (p : Key B) := fun i => w i (p i)
  let M := Matrix.of fun a b => C (u a) (u b)
  let N := Matrix.of fun p q => C (v p) (v q)
  change M.rank ≤ N.rank
  cases isEmpty_or_nonempty (Key B) with
  | inl empty =>
    have zero : M = 0 := by
      ext a b
      let d : ∀ i, B i → ℝ := fun i => if i ∈ L then c a i else c b i
      have h (i) (x : A i) : (∑ j, d i j * w i j x) =
          mix (A := fun i => A i → ℝ) L (u a) (u b) i x := by
        by_cases hi : i ∈ L <;> simp [mix,d,hi,exp]
      exact (contract_expand X _ w d h).trans (sum_of_isEmpty _)
    rw [zero,Matrix.rank_zero]
    exact Nat.zero_le _
  | inr nz =>
    obtain ⟨z⟩ := nz
    choose l hl using fun a => contract_mix_left X L (u a) w (c a) (exp a) z
    choose r hr using fun a => contract_mix_left X Lᶜ (u a) w (c a) (exp a) z
    have swap (a b : ∀ i, A i → ℝ) :
        mix (A := fun i => A i → ℝ) Lᶜ a b = mix (A := fun i => A i → ℝ) L b a := by
      funext i
      by_cases hi : i ∈ L <;> simp [mix,hi]
    simp only [swap] at hr
    let P := Matrix.of l
    let Q := Matrix.of fun q b => r b q
    have eq : M = P * (N * Q) := by
      ext a b
      rw [Matrix.mul_apply]
      refine (hl a (u b)).trans (sum_congr rfl fun p _ => ?_)
      rw [Matrix.mul_apply,hr b]
      exact congrArg (l a p * ·) (sum_congr rfl fun q _ => mul_comm _ _)
    rw [eq]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

theorem four_contract_span {A : Fin 4 → Type} [∀ i, Fintype (A i)] {J : Fin 4 → Type}
    (s : (i : Fin 4) → J i → A i → ℚ) (X : Tensor A) (L : Finset (Fin 4)) :
    ∃ (U : Type) (_ : Fintype U) (v : U → ∀ i, A i → ℤ),
      Fintype.card U ≤ Fintype.card (Key A) ∧ (∀ a i, Ternary (v a i)) ∧
      (∀ a i, Annihilates (s i) (v a i)) ∧
      ∀ (D : Type) [Fintype D] (u : D → ∀ i, A i → ℝ),
        (∀ a i, u a i ∈ Submodule.span ℝ (smallVectors (s i))) →
        (Matrix.of fun a b => contract (fun x => (X x : ℝ))
          (mix (A := fun i => A i → ℝ) L (u a) (u b))).rank ≤
        ((Matrix.of fun a b => intContract X
          (mix (A := fun i => A i → ℤ) L (v a) (v b))).map (Rat.cast : ℚ → ℝ)).rank := by
  choose w hw _ sp using fun i => small_basis (s i)
  let B (i) := Fin (Fintype.card (A i) - smallCodim (s i))
  let v (p : Key B) := fun i => w i (p i)
  refine ⟨Key B,inferInstance,v,?_,fun p i => (hw i (p i)).1,fun p i => (hw i (p i)).2,?_⟩
  · rw [Fintype.card_pi,Fintype.card_pi]
    exact prod_le_prod' fun i _ => by simp [B]
  intro D inst u hu
  have member (a : D) (i) :
      u a i ∈ Submodule.span ℝ (Set.range (fun j x => (w i j x : ℝ))) := by
    rw [sp i]
    exact hu a i
  choose c hc using fun a i => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (member a i)
  have exp (a : D) (i) (x : A i) : (∑ j, c a i j * (w i j x : ℝ)) = u a i x := by
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (hc a i) x
  refine (contract_rank (B := B) (fun x => (X x : ℝ)) L u
    (fun i j x => (w i j x : ℝ)) c exp).trans_eq (congrArg Matrix.rank ?_)
  ext a b
  rw [Matrix.map_apply, Matrix.of_apply,Matrix.of_apply,intContract_real]
  refine congrArg (contract _) ?_
  funext i x
  by_cases hi : i ∈ L <;> simp [mix,hi,v]

#print axioms four_contract_span
end ATG.Geo
