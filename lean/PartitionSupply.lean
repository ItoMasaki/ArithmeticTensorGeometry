import PartitionBounded
import GeoFactor
import GeoWords

/-! For each branch word, choose any of the seven cuts. The resulting
partition of the mapped supply has one summand per word, copy and block.
The height bound uses the size of the source key space. -/
namespace ATG.Partition
open ATG.ModOrder ATG.Geo ATG.Precision Finset
open scoped Classical

variable {A B : Fin 4 → Type} {J : Type} [Fintype J]

/-- Pin coordinates outside each side before evaluating the corresponding
factor. This gives locality even if the original factors read full keys. -/
private theorem block_factors [∀ i, Fintype (B i)] {β : Type} [Fintype β]
    {Y : Tensor B} {L : Finset (Fin 4)} (W : Blocks L Y β)
    (f : Maps A B J) {K b : ℕ} (bound : Bounded K f) (size : Fintype.card (Key B) ≤ 2^b) :
    ∃ F G : J × β → Key A → ℚ, (∀ d, Reads L (F d)) ∧ (∀ d, Reads Lᶜ (G d)) ∧
      (∀ d x, Height (4*K+b) (F d x)) ∧ ∀ x, run f Y x = ∑ d, F d x * G d x := by
  cases isEmpty_or_nonempty (Key A) with
  | inl h =>
    exact ⟨fun _ _ => 0,fun _ _ => 0,fun _ x => isEmptyElim x,fun _ x => isEmptyElim x,
      fun _ _ => Height.zero _,fun x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨z⟩ := h
    obtain ⟨F,G,hF,_,eq⟩ := factor_mix id id W f bound size
    refine ⟨fun d x => F (mix L x z) d,fun d x => G (mix L z x) d,?_,?_,?_,?_⟩
    · intro d x y hxy
      have e : mix L x z = mix L y z := by
        funext i
        by_cases hi : i ∈ L <;> simp [mix,hi,hxy]
      simp only [e]
    · intro d x y hxy
      have e : mix L z x = mix L z y := by
        funext i
        by_cases hi : i ∈ L
        · simp [mix,hi]
        · simp [mix,hi,hxy i (mem_compl.mpr hi)]
      simp only [e]
    · intro d x
      simpa only [Fintype.card_fin] using hF (mix L x z) d
    · intro x
      have e : mix L (mix L x z) (mix L z x) = x := by
        funext i
        by_cases hi : i ∈ L <;> simp [mix,hi]
      exact (congrArg (run f Y) e.symm).trans (eq _ _)

theorem supply_bounded {I : Type} [Fintype I]
    (S : I → Finset (Fin 4)) (x : I → ℕ) (k n : ℕ)
    (L : (Fin n → I) → Finset (Fin 4)) (hc : ∀ w, L w ∈ cuts)
    (f : Maps A (Axis (supply S x k).axis n) J) {K b : ℕ} (bound : Bounded K f)
    (size : Fintype.card (Key (Axis (supply S x k).axis n)) ≤ 2^b) :
    ∃ (D : Type) (_ : Fintype D) (P : D → Finset (Fin 4)),
      BoundedPartition (run f (power (supply S x k).entries n)) P (4*K+b) ∧
        Fintype.card D = Fintype.card J * ∑ w : Fin n → I, ∏ j,
          (2^k * 2^(if Cross (L w) (S (w j)) then x (w j) else 0)) := by
  obtain ⟨Y,β,inst,dec,card,blocks⟩ :=
    supply_words S x k n L fun w => (classify _).mpr (.inl (hc w))
  choose F G hf hg height eq using fun w =>
    block_factors (Classical.choice (blocks w)) f bound size
  let D := Σ w, J × β w
  refine ⟨D,inferInstance,fun d => L d.1,⟨fun d => hc d.1,fun d => F d.1 d.2,
    fun d => G d.1 d.2,fun d => hf d.1 d.2,fun d => hg d.1 d.2,
    fun d => height d.1 d.2,?_⟩,?_⟩
  · intro a
    rw [Fintype.sum_sigma]
    simp_rw [← eq]
    simp only [run,dec,mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  · simp only [D,Fintype.card_sigma,Fintype.card_prod,card,mul_sum]

#print axioms supply_bounded
end ATG.Partition
