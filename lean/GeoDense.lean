import GeoCut

/-! Dominate any dyadic tensor by the diagonal indexed by its full keys.
Each diagonal letter is one rectangle across every cut, including empty
sides. The local maps read the corresponding letter at each site and
insert the desired coefficient once. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder Finset

theorem dense {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (L : Finset ι) (Y : Based ι) :
    ∃ (Z : Based ι) (β : Type) (_ : Fintype β), Y ≤ Z ∧ Nonempty (Blocks L Z.entries β) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let B := fun _ : ι => Key Y.axis
  let diag : Tensor B := fun w => ∑ p : Key Y.axis, if w = (fun _ => p) then 1 else 0
  have eq (w : Key B) (p : Key Y.axis) (h : w = fun _ => p) : diag w = 1 := by
    unfold diag
    rw [sum_eq_single p]
    · rw [if_pos h]
    · intro q _ ne
      exact if_neg fun e => ne (congrFun (e.symm.trans h) i₀)
    · simp
  have hd : Dyadic diag := by
    refine ⟨0,fun w => ?_⟩
    by_cases c : ∃ p, w = fun _ => p
    · obtain ⟨p,h⟩ := c
      rw [eq w p h]
      exact Height.one _
    · push_neg at c
      simp only [diag,if_neg (c _),sum_const_zero]
      exact Height.zero _
  let Z : Based ι := ⟨B,diag,hd⟩
  refine ⟨Z,Key Y.axis,inferInstance,?_,?_⟩
  · let f : Maps Y.axis B Unit := fun i _ x p =>
      if x = p i then (if i = i₀ then Y.entries p else 1) else 0
    obtain ⟨h,hy⟩ := Y.dyadic
    have hf : Bounded h f := by
      intro i j x p
      dsimp [f]
      split
      · split
        · exact hy _
        · exact Height.one _
      · exact Height.zero _
    apply Rel.of_exact Y.dyadic hd hf
    funext x
    unfold run
    rw [Fintype.sum_unique,sum_eq_single (fun _ => x)]
    · rw [eq _ x rfl,mul_one]
      simp [f]
    · intro w _ ne
      by_cases c : ∃ p, w = fun _ => p
      · obtain ⟨p,rfl⟩ := c
        have diff : x ≠ p := fun e => ne (by rw [e])
        obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
        rw [prod_eq_zero (mem_univ i) (show f i default (x i) p = 0 from if_neg hi),zero_mul]
      · push_neg at c
        simp only [diag,if_neg (c _),sum_const_zero,mul_zero]
    · simp
  · let F : Key B → Key Y.axis → ℚ := fun u p => if ∀ i ∈ L, u i = p then 1 else 0
    let G : Key B → Key Y.axis → ℚ := fun v p => if ∀ i ∉ L, v i = p then 1 else 0
    refine ⟨F,G,?_,?_,?_⟩
    · intro u p
      unfold F
      split
      · exact Height.one _
      · exact Height.zero _
    · intro v p
      unfold G
      split
      · exact Height.one _
      · exact Height.zero _
    · intro u v
      change diag (mix L u v) = _
      refine sum_congr rfl fun p _ => ?_
      have iff : (mix L u v = fun _ => p) ↔
          (∀ i ∈ L, u i = p) ∧ (∀ i ∉ L, v i = p) := by
        constructor
        · intro h
          exact ⟨fun i hi => by simpa [mix,hi] using congrFun h i,
            fun i hi => by simpa [mix,hi] using congrFun h i⟩
        · rintro ⟨hu,hv⟩
          funext i
          by_cases hi : i ∈ L
          · simp [mix,hi,hu i hi]
          · simp [mix,hi,hv i hi]
      simp only [iff,F,G]
      split_ifs <;> simp_all

#print axioms dense
end ATG.Geo
