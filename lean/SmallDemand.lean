import SmallSurvival
import SmallEmbed
import SmallExtend
import SliceGram
import SlicePower
import SliceSites

/-! Integer contractions on the original axes of a shared-label demand.
Only the effective dimensions enter the budget and the amplitude bound. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I]

theorem labels_height_zero (S : I → Finset ι) (d : I → ℕ) (n : ℕ)
    (x : Key (Axis (labels S d).axis n)) :
    Height 0 (power (labels S d).entries n x) := by
  have term (j : Fin n) : Height 0 ((labels S d).entries (fun i => x i j)) := by
    change Height 0 (if Agree S d _ then 1 else 0)
    split
    · exact Height.one _
    · exact Height.zero _
  simpa only [power,mul_zero] using Height.prod term

variable [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]

/-- Test all factor families simultaneously. Pinning makes the reduced
power isotropic. Extension by zero keeps the witness integral and the
bound on its value independent of the private alphabets. -/
theorem labels_witness (S : I → Finset ι) (d : I → ℕ) (hd : ∀ p, 0 < d p) (n : ℕ)
    (f : (i : ι) → J i → Axis (labels S d).axis n i → ℚ)
    (h : ι → ℕ) (hf : ∀ i j a, Height (h i) (f i j a))
    (loss : normalizedLoss (fun i => siteDim S d i ^ n) (fun i => Fintype.card (J i)) h < 1) :
    ∃ v : ∀ i, Axis (labels S d).axis n i → ℤ, (∀ i, Ternary (v i)) ∧
      (∀ i, Annihilates (f i) (v i)) ∧ ∃ k : ℤ, k ≠ 0 ∧
      intContract (power (labels S d).entries n) v = k ∧
      |k| ≤ (↑(∏ i, siteDim S d i ^ n : ℕ) : ℤ) := by
  obtain ⟨e,he⟩ := pin_embedding S d hd n
  obtain ⟨gram,pos⟩ := labels_gram (core S) d hd (core_shared S)
  obtain ⟨iso,positive⟩ := gram_power gram pos n
  obtain ⟨u,small,ann,nz⟩ := survives_height iso positive (fun i j a => f i j (e i a))
    h (fun i j a => hf i j (e i a)) (by simpa only [siteDim_power] using loss)
  obtain ⟨k,hk,bd⟩ := intContract_bound (labels_height_zero (core S) d n) small
  refine ⟨fun i => extendZero (e i) (u i),fun i => extend_ternary _ (small i),
    fun i => extend_annihilates _ _ (ann i),k,?_,?_,?_⟩
  · intro zero
    exact nz (hk.trans (by simp [zero]))
  · rw [intContract_extend,funext he]
    exact hk
  · rw [Fintype.card_pi] at bd
    simpa only [siteDim_power] using bd

/-- The same ternary functional annihilates a mixed slice sum and
takes a nonzero integer value on the demand. -/
theorem separate_slices (S : I → Finset ι) (d : I → ℕ) (hd : ∀ p, 0 < d p) (n : ℕ)
    {Y : Tensor (Axis (labels S d).axis n)}
    (f : (i : ι) → J i → Axis (labels S d).axis n i → ℚ)
    (g : (i : ι) → J i → Key (Axis (labels S d).axis n) → ℚ)
    (hg : ∀ i j x c, g i j (Function.update x i c) = g i j x)
    (eq : ∀ x, Y x = ∑ i, ∑ j, f i j (x i) * g i j x)
    (h : ι → ℕ) (hf : ∀ i j a, Height (h i) (f i j a))
    (loss : normalizedLoss (fun i => siteDim S d i ^ n) (fun i => Fintype.card (J i)) h < 1) :
    ∃ v : ∀ i, Axis (labels S d).axis n i → ℤ, (∀ i, Ternary (v i)) ∧
      intContract Y v = 0 ∧ ∃ k : ℤ, k ≠ 0 ∧
      intContract (power (labels S d).entries n) v = k ∧
      |k| ≤ (↑(∏ i, siteDim S d i ^ n : ℕ) : ℤ) := by
  obtain ⟨v,small,ann,rest⟩ := labels_witness S d hd n f h hf loss
  exact ⟨v,small,intContract_cancel f g hg eq ann,rest⟩

#print axioms labels_height_zero
#print axioms labels_witness
#print axioms separate_slices
end ATG.Slices
