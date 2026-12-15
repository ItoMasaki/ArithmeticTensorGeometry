import SmallKernel

/-! A cube supported on quotient basis coordinates injects into the
space of binary sums. Its dimension also bounds the number of summands
in each code, independently of the ambient alphabet size. -/
namespace ATG.Slices
open ATG.ModOrder Finset

variable {D J : Type} [Fintype D] [Fintype J]

theorem smallCodim_count (f : J → D → ℚ) (h : ℕ) (hf : ∀ j a, Height h (f j a)) :
    2 ^ smallCodim f ≤ (smallCodim f * 2^(2*h) + 1) ^ Fintype.card J := by
  classical
  obtain ⟨s,card,ind⟩ := independent_cube (smallSpan f)
  have size : Fintype.card s = smallCodim f := (Fintype.card_coe s).trans card
  obtain ⟨code,kill⟩ := binary_code (fun j (a : s) => f j a) h (fun j a => hf j a)
  have inj : Function.Injective code := by
    intro u v eq
    let diff (a : s) : ℤ := (if u a then 1 else 0) - (if v a then 1 else 0)
    let z (i : D) : ℤ := if hi : i ∈ s then diff ⟨i,hi⟩ else 0
    have inside (a : s) : z a = diff a := by simp [z]
    have outside (i : D) (hi : i ∉ s) : z i = 0 := dif_neg hi
    have tern : Ternary z := by
      intro i
      by_cases hi : i ∈ s
      · rw [show z i = diff ⟨i,hi⟩ from inside ⟨i,hi⟩]
        unfold diff
        split <;> split <;> norm_num
      · simp [outside i hi]
    have ann : Annihilates f z := by
      intro j
      rw [← sum_subset (subset_univ s) (fun i _ hi => by simp [outside i hi]),
        sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
      simp only [inside]
      exact kill u v eq j
    have hz : (fun i => (z i : ℝ)) = 0 :=
      ind _ (Submodule.subset_span ⟨z,tern,ann,rfl⟩) (fun i hi => by simp [outside i hi])
    funext a
    have ha : (diff a : ℝ) = 0 := by rw [← inside]; exact congrFun hz a
    cases h₁ : u a <;> cases h₂ : v a <;> first | rfl | norm_num [diff,h₁,h₂] at ha
  have bound := Fintype.card_le_of_injective _ inj
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,size] using bound

#print axioms smallCodim_count
end ATG.Slices
