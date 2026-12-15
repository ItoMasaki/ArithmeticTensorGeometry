import GeoCut

/-! Split each restriction sum into two sums over the sides of a cut.
Pinning unused coordinates gives a bijection with the original key space
and bounds the number of terms on either side by its size. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder Finset

variable {ι α β J : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [Fintype β] [Fintype J] {A B : ι → Type} [∀ i, Fintype (B i)]
    {X : Tensor A} {Y : Tensor B} {L : Finset ι} {K k : ℕ}

omit [Fintype ι] [∀ i, Fintype (B i)] in
private def halves (L : Finset ι) (a : Key B) :
    {u : Key B // ∀ i ∉ L, u i = a i} × {v : Key B // ∀ i ∈ L, v i = a i} ≃ Key B where
  toFun p := mix L p.1.val p.2.val
  invFun w := (⟨mix L w a, by intro i hi; simp [mix,hi]⟩,
               ⟨mix L a w, by intro i hi; simp [mix,hi]⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases hi : i ∈ L
      · simp [mix,hi]
      · simp [mix,hi,p.1.property i hi]
    · apply Subtype.ext
      funext i
      by_cases hi : i ∈ L
      · simp [mix,hi,p.2.property i hi]
      · simp [mix,hi]
  right_inv w := by
    funext i
    by_cases hi : i ∈ L <;> simp [mix,hi]

omit [DecidableEq α] in
/-- The rank upper bound uses only the row and column readings, with
no requirement that the output contain an identity minor on this cut. -/
theorem factor_mix (row col : α → Key A) (W : Blocks L Y β)
    (f : Maps A B J) (bound : Bounded K f) (size : Fintype.card (Key B) ≤ 2^k) :
    ∃ F G : α → J × β → ℚ,
      (∀ u p, Height (Fintype.card ι*K + k) (F u p)) ∧
      (∀ v p, Height (Fintype.card ι*K + k) (G v p)) ∧
      ∀ u v, run f Y (mix L (row u) (col v)) = ∑ p, F u p * G v p := by
  classical
  cases isEmpty_or_nonempty (Key B) with
  | inl h =>
    exact ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => Height.zero _,fun _ _ => Height.zero _,
      fun _ _ => by simp [run]⟩
  | inr h =>
    obtain ⟨a⟩ := h
    let U := {u : Key B // ∀ i ∉ L, u i = a i}
    let V := {v : Key B // ∀ i ∈ L, v i = a i}
    let P (u : α) (j : J) (y : U) :=
      ∏ i, if i ∈ L then f i j (row u i) (y.val i) else 1
    let Q (v : α) (j : J) (z : V) :=
      ∏ i, if i ∈ L then 1 else f i j (col v i) (z.val i)
    let F (u : α) (p : J × β) := ∑ y : U, P u p.1 y * W.left y.val p.2
    let G (v : α) (p : J × β) := ∑ z : V, Q v p.1 z * W.right z.val p.2
    refine ⟨F,G,?_,?_,?_⟩
    · intro u p
      apply Height.sum ((Fintype.card_le_of_injective (fun y : U => y.val)
        Subtype.val_injective).trans size)
      intro y
      have hP : Height (Fintype.card ι*K) (P u p.1 y) := by
        apply Height.prod
        intro i
        split
        · exact bound _ _ _ _
        · exact Height.one _
      exact hP.mul (W.hl _ _)
    · intro v p
      apply Height.sum ((Fintype.card_le_of_injective (fun z : V => z.val)
        Subtype.val_injective).trans size)
      intro z
      have hQ : Height (Fintype.card ι*K) (Q v p.1 z) := by
        apply Height.prod
        intro i
        split
        · exact Height.one _
        · exact bound _ _ _ _
      exact hQ.mul (W.hr _ _)
    · intro u v
      rw [run,Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp (halves L a),Fintype.sum_prod_type]
      dsimp only [F,G]
      simp_rw [sum_mul,mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      have hprod : (∏ i, f i j (mix L (row u) (col v) i)
          (halves L a (y,z) i)) = P u j y * Q v j z := by
        unfold P Q
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ L <;> simp [halves,mix,hi]
      rw [hprod]
      change _ * Y (mix L y.val z.val) = _
      rw [W.entry,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring

theorem factor (Z : Minor L X α) (W : Blocks L Y β)
    (f : Maps A B J) (bound : Bounded K f) (size : Fintype.card (Key B) ≤ 2^k) :
    ∃ F G : α → J × β → ℚ,
      (∀ u p, Height (Fintype.card ι*K + k) (F u p)) ∧
      (∀ v p, Height (Fintype.card ι*K + k) (G v p)) ∧
      ∀ u v, run f Y (mix L (Z.row u) (Z.col v)) = ∑ p, F u p * G v p :=
  factor_mix Z.row Z.col W f bound size

#print axioms factor_mix
#print axioms factor
end ATG.Geo
