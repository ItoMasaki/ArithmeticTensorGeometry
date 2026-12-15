import PrecisionSupply

/-! A diagonal supply with one branch per key covers every based tensor.
One unused branch keeps the menu nonempty even if some axis is empty. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset

theorem supply_cover {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X : Based ι) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (S : I → Finset ι) (x : I → ℕ) (k : ℕ),
      X ≤ supply S x k := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let I := Option (Key X.axis)
  let S : I → Finset ι := fun _ => ∅
  let t : I → ℕ := fun _ => 0
  let Y := supply S t 0
  let z : Fin (2^0) := ⟨0,by decide⟩
  haveI : Subsingleton (Fin (2^0)) := by rw [pow_zero]; infer_instance
  refine ⟨I,inferInstance,inferInstance,S,t,0,?_⟩
  let letter (p : I) : Key Y.axis := fun _ => (z,⟨p,fun _ => z⟩)
  let f : Maps X.axis Y.axis Unit := fun i _ u y =>
    Option.elim y.2.1 0 fun p =>
      if u = p i then (if i = i₀ then X.entries p else 1) else 0
  obtain ⟨h,hX⟩ := X.dyadic
  have hf : Bounded h f := by
    intro i j u y
    unfold f
    cases y.2.1 with
    | none => exact Height.zero _
    | some p =>
      dsimp only [Option.elim]
      split
      · split
        · exact hX _
        · exact Height.one _
      · exact Height.zero _
  apply Rel.of_exact X.dyadic Y.dyadic hf
  funext u
  unfold run
  rw [Fintype.sum_unique,sum_eq_single (letter (some u))]
  · have one : Y.entries (letter (some u)) = 1 := by
      exact if_pos ⟨z,some u,z,fun _ => rfl⟩
    rw [one,mul_one]
    simp [f,letter]
  · intro y _ ne
    by_cases hn : Y.entries y = 0
    · rw [hn,mul_zero]
    have diag : ∃ p, y = letter p := by
      simp only [Y,supply] at hn
      split at hn
      · rename_i yes
        obtain ⟨j,p,v,hp⟩ := yes
        have hj : j = z := Subsingleton.elim _ _
        have hv : v = z := Subsingleton.elim (α := Fin (2^0)) _ _
        subst j v
        exact ⟨p,funext hp⟩
      · exact (hn rfl).elim
    obtain ⟨p,rfl⟩ := diag
    cases p with
    | none => rw [prod_eq_zero (mem_univ i₀) (by rfl),zero_mul]
    | some p =>
      have diff : u ≠ p := fun e => ne (by rw [e])
      obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
      rw [prod_eq_zero (mem_univ i) (show f i default (u i) (letter (some p) i) = 0
        from if_neg hi),zero_mul]
  · simp

#print axioms supply_cover
end ATG.Geo
