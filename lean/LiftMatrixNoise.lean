import LiftCore
import FluxMinor

/-! Turn the entrywise noise of a real matrix near the identity into
ordinary and grid rank bounds. The common denominator of the small
error clears the entire approximant, including the unbounded high term. -/
namespace ATG.Lift
open ATG.Precision ATG.Dyadic Matrix

private theorem clear_entry {D h q : ℕ} {u : ℤ} {t : ℝ}
    (hd : 2 ≤ D) (noise : Noise true D h q (u : ℚ) t) :
    ∃ a z : ℤ, ((D:ℝ)^h)⁻¹ * a = t ∧
      |(u:ℝ) - (t + (D:ℝ)^q * z)| ≤ ((D:ℝ)^q)⁻¹ := by
  obtain ⟨z,l,eq,hl,w,hw⟩ := noise
  have he : (u:ℝ) = t + (D:ℝ)^q * z + l := by simpa using eq
  refine ⟨(D:ℤ)^h * (u - (D:ℤ)^q*z) - w,z,?_,?_⟩
  · have pos : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    rw [← div_eq_inv_mul, div_eq_iff (by positivity)]
    push_cast
    rw [← hw, he]
    ring
  · rw [he,add_sub_cancel_left]
    rwa [Real.norm_eq_abs] at hl

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

omit [DecidableEq α] in
private theorem small {D q : ℕ} (tiny : 4 * Fintype.card α ≤ D^q) :
    ((D:ℝ)^q)⁻¹ ≤ (1/4:ℝ)/Fintype.card α := by
  have pos : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [← div_mul_eq_div_div,one_div]
  exact inv_anti₀ (by positivity) (by exact_mod_cast tiny)

theorem noisy_identity {D h q : ℕ} (hd : 2 ≤ D) (hq : 0 < q)
    (tiny : 4 * Fintype.card α ≤ D^q) (M : Matrix α α ℝ)
    (noise : ∀ i j, Noise true D h q (if i=j then 1 else 0) (M i j)) :
    Fintype.card α ≤ 4*(2+h)*M.rank := by
  have clean (i j : α) : Noise true D h q ((1 : Matrix α α ℤ) i j : ℚ) (M i j) := by
    simpa [one_apply] using noise i j
  choose a z ha hz using fun i j => clear_entry hd (clean i j)
  let A := Matrix.of a
  let H := Matrix.of z
  have scaled : Radix.scaled D A h = M := by
    ext i j
    exact ha i j
  have err (i j : α) : |((1 : Matrix α α ℤ) i j : ℝ) -
      Radix.perturbed D A H h q i j| ≤ (1/4:ℝ)/Fintype.card α := by
    rw [Radix.perturbed,scaled]
    exact (hz i j).trans (small tiny)
  let e := (Fintype.equivFin α).symm
  have rank := Flux.signed_grid_rank (1 : Matrix α α ℤ) e e (fun _ => 1)
    Fintype.card_pos (fun _ => Or.inl rfl) (fun i j => by simp [one_apply])
    D hd A H hq err
  rw [scaled] at rank
  exact_mod_cast rank

theorem clean_identity {q : ℕ} (tiny : 4 * Fintype.card α ≤ 2^q) (M : Matrix α α ℝ)
    (noise : ∀ i j, Noise false 2 0 q (if i=j then 1 else 0) (M i j)) :
    Fintype.card α ≤ 4*(2+0)*M.rank := by
  have err (i j : α) : |((1 : Matrix α α ℤ) i j : ℝ) - M i j| ≤ (1/2:ℝ)/Fintype.card α := by
    have le : |((1 : Matrix α α ℤ) i j : ℝ) - M i j| ≤ ((2:ℝ)^q)⁻¹ := by
      by_cases hij : i = j <;> simpa [hij,Noise,one_apply,Real.norm_eq_abs] using noise i j
    exact (le.trans (small tiny)).trans (div_le_div_of_nonneg_right
      (by norm_num) (Nat.cast_nonneg _))
  let e := (Fintype.equivFin α).symm
  have rank := Flux.signed_rank (1 : Matrix α α ℤ) e e (fun _ => 1)
    Fintype.card_pos (fun _ => Or.inl rfl) (fun i j => by simp [one_apply]) M err
  omega

#print axioms noisy_identity
#print axioms clean_identity

variable {K : Type} [RCLike K]

/-- Small absolute errors preserve injectivity over either field. -/
theorem clean_over {q : ℕ} (tiny : 4 * Fintype.card α ≤ 2^q) (M : Matrix α α K)
    (noise : ∀ i j, Noise false 2 0 q (if i=j then 1 else 0) (M i j)) :
    Fintype.card α ≤ 4*(2+0)*M.rank := by
  have err (i j : α) : ‖(1 - M) i j‖ ≤ (1/4:ℝ)/Fintype.card α := by
    refine le_trans ?_ (small tiny)
    by_cases hij : i = j <;> simpa [hij, Noise,one_apply] using noise i j
  have nz : M.det ≠ 0 := by
    intro hd
    obtain ⟨v,hv,ker⟩ := exists_mulVec_eq_zero_iff.mpr hd
    have h : (1-M) *ᵥ v = v := by rw [sub_mulVec,one_mulVec,ker,sub_zero]
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => ‖v j‖) Finset.univ_nonempty
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
    have pos : 0 < ‖v i‖ := (norm_pos_iff.mpr (show v k ≠ 0 from hk)).trans_le
      (hi k (Finset.mem_univ k))
    have card : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    apply lt_irrefl ‖v i‖
    calc
      ‖v i‖ = ‖∑ j, (1-M) i j * v j‖ := congrArg norm (congrFun h.symm i)
      _ ≤ ∑ j, ‖(1-M) i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : α, ((1/4:ℝ)/Fintype.card α) * ‖v i‖ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul (err i j) (hi j hj) (norm_nonneg _) (by positivity)
      _ = (1/4:ℝ) * ‖v i‖ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ card.ne']
      _ < _ := by linarith
  rw [rank_of_isUnit M ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))]
  omega

private theorem descend {D h q : ℕ} {t : ℚ} {a : K} (hd : 2 ≤ D)
    (noise : Noise true D h q t a) :
    ∃ v : ℝ, (v : K) = a ∧ Noise true D h q t v := by
  obtain ⟨z,l,eq,hl,w,hw⟩ := noise
  let r := (w:ℝ)/(D:ℝ)^h
  have hp : (D:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr : (r:K) = l := by
    simp only [r,RCLike.ofReal_div,RCLike.ofReal_intCast,RCLike.ofReal_pow,RCLike.ofReal_natCast]
    rw [div_eq_iff (pow_ne_zero _ hp),← hw,mul_comm]
  refine ⟨(t:ℝ) - (D:ℝ)^q*z - r, ?_, z, r, ?_, ?_, w, ?_⟩
  · simp only [RCLike.ofReal_sub,RCLike.ofReal_ratCast,RCLike.ofReal_mul,
      RCLike.ofReal_pow,RCLike.ofReal_natCast,RCLike.ofReal_intCast,hr]
    rw [eq]
    ring
  · ring
  · rwa [← hr, RCLike.norm_ofReal, ← Real.norm_eq_abs] at hl
  · have pos : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    exact mul_div_cancel₀ _ (pow_ne_zero _ pos.ne')

omit [DecidableEq α] [Nonempty α] in
private theorem preserve_rank (V : Matrix α α ℝ) (M : Matrix α α K)
    (eq : ∀ i j, (V i j : K) = M i j) : V.rank ≤ M.rank := by
  obtain ⟨f,g,_,_,det⟩ := minor V
  have he : (algebraMap ℝ K).mapMatrix (V.submatrix f g) = M.submatrix f g := by
    ext i j
    exact eq _ _
  have nz : (M.submatrix f g).det ≠ 0 := by
    rw [← he, ← RingHom.map_det]
    exact RCLike.ofReal_ne_zero.mpr det
  classical
  have rows : (M.submatrix f id).rank ≤ M.rank := by
    have h := submatrix_mul (1 : Matrix α α K) M f id id Function.bijective_id
    rw [Matrix.one_mul, submatrix_id_id] at h
    rw [h]
    exact rank_mul_le_right _ _
  have le : (M.submatrix f g).rank ≤ M.rank := by
    have h := submatrix_mul (M.submatrix f id) (1 : Matrix α α K) id id g Function.bijective_id
    rw [Matrix.mul_one, submatrix_id_id, submatrix_submatrix] at h
    change M.submatrix f g = _ at h
    rw [h]
    exact (rank_mul_le_left _ _).trans rows
  rwa [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz)),
    Fintype.card_fin] at le

/-- A cleared low error is real. Hence the whole array descends to a
real matrix, and a maximal nonzero minor stays nonzero after inclusion. -/
theorem noisy_over {D h q : ℕ} (hd : 2 ≤ D) (hq : 0 < q)
    (tiny : 4 * Fintype.card α ≤ D^q) (M : Matrix α α K)
    (noise : ∀ i j, Noise true D h q (if i=j then 1 else 0) (M i j)) :
    Fintype.card α ≤ 4*(2+h)*M.rank := by
  choose v he hv using fun i j => descend hd (noise i j)
  exact (noisy_identity hd hq tiny (Matrix.of v) hv).trans
    (Nat.mul_le_mul_left _ (preserve_rank (Matrix.of v) M he))

#print axioms clean_over
#print axioms noisy_over
end ATG.Lift
