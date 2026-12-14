import LiftFull
import LiftSharedSpectrum

/-! All labels are shared on the entire finite site set. A target
letter is a tuple of independent readings. A supply letter instead
records a direct-sum branch, its reading and a common selector. -/
noncomputable section
namespace ATG.Lift.Full
open ATG.ModOrder ATG.Precision Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (K : Type) [RCLike K] {I : Type} [Fintype I] [DecidableEq I]

theorem target_rank_over (i₀ : ι) (t : I → ℕ) :
    (Shared.matrix i₀ (castData K (target (sites ι I) t))).rank = 2 ^ (∑ p, t p) := by
  rw [Shared.diagonal_rank K i₀ _ (targetEquiv t) (target_entry t), Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

theorem supply_rank_over (i₀ : ι) (x : I → ℕ) (k : ℕ) :
    (Shared.matrix i₀ (castData K (supply (sites ι I) x k))).rank =
      2^k * ∑ p, 2 ^ x p := by
  rw [Shared.diagonal_rank K i₀ _ (supplyEquiv x k) (supply_entry x k),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]

variable [Nonempty I]

/-- This point tests the cut separating a chosen site from all other sites. -/
def spectrumOver (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (i₀ : ι) :
    Spectrum (sites ι I) K where
  Point := Unit
  eval _ _ _ Z := (Shared.matrix i₀ Z).rank
  select _ _ _ _ _ e Y := Nat.cast_le.mpr (Shared.matrix_select i₀ e Y)
  value _ _ := 2
  on_bit _ i := by simp [target_rank_over]
  one_le _ _ := by norm_num
  nontrivial _ := ⟨Classical.choice (inferInstance : Nonempty I), by norm_num⟩
  on_sum _ x := by simp [supply_rank_over]

theorem sum_eval_over (i₀ : ι) (x : I → ℕ) :
    (spectrumOver K I i₀).eval () _ (castData K (supply (sites ι I) x 0)) =
      ∑ p, (2 : ℝ) ^ x p := by
  simp [spectrumOver,supply_rank_over]

theorem read_rank_over (i₀ : ι) (t : I → ℕ) (n : ℕ)
    (Z : Data K (Axis (target (sites ι I) t).axis n)) :
    ((of (fun u v : Fin n → ((p : I) → Fin (2^t p)) =>
      Z (fun i => if i = i₀ then read t n i u else read t n i v))).rank : ℝ) ≤
      (spectrumOver K I i₀).eval () _ Z := by
  apply Nat.cast_le.mpr
  let cols (v : Fin n → ((p : I) → Fin (2^t p))) :
      Shared.Columns i₀ (Axis (target (sites ι I) t).axis n) :=
    fun i => read t n i.val v
  refine le_of_eq_of_le ?_ (Shared.subrank (Shared.matrix i₀ Z) (read t n i₀) cols)
  congr 1
  ext u v
  apply congrArg Z
  funext i
  by_cases h : i = i₀
  · subst i; simp [Shared.combine]
  · simp [Shared.combine,h,cols]

#print axioms target_rank_over
#print axioms supply_rank_over
#print axioms spectrumOver
#print axioms sum_eval_over
#print axioms read_rank_over
end ATG.Lift.Full
