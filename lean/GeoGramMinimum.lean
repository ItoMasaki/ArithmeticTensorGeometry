import GeoGramCompact
import GeoGaussTarget

/-! The supply slack for a fixed comparison attains its minimum at a
four-point realization of full width one. Homogeneity exports that
single bound to every geometric cut profile, including zero width. -/
noncomputable section
namespace ATG.Geo
open Finset ATG.Precision

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty I]
    (T : A → Finset (Fin 4)) (t : A → ℕ) (S : I → Finset (Fin 4)) (x : I → ℕ) (k : ℕ)
    (ht : ∀ i, (T i).Nonempty) (hs : ∀ i, (S i).Nonempty)

/-- At scale one the supply price is a logarithm of a positive finite sum. -/
def gramMargin (p : Fin 4 → GramPoint) : ℝ :=
  sumPrice (fun i => gaussianWidth (S i) (hs i) p) x 1 + (k : ℝ) -
    ∑ i, (t i : ℝ) * gaussianWidth (T i) (ht i) p

theorem gram_margin_continuous : Continuous (gramMargin T t S x k ht hs) := by
  have mass : Continuous (fun p : Fin 4 → GramPoint =>
      ∑ i, (2:ℝ)^((x i : ℝ) * gaussianWidth (S i) (hs i) p)) := by
    simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    exact continuous_finset_sum _ fun i _ => Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul (gaussian_width_continuous _ (hs i))))
  unfold gramMargin
  simp only [sumPrice,one_ne_zero,if_false,div_one,one_mul]
  exact (((mass.log (fun _ => (sum_pos (fun i _ => by positivity) univ_nonempty).ne')).div_const
    (Real.log 2)).add continuous_const).sub (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (gaussian_width_continuous _ (ht i)))

theorem gram_margin_scale (P : Cuts (Fin 4)) (p : Fin 4 → GramPoint)
    (scale : ∀ s h, width P.w s = width P.w univ * gaussianWidth s h p) :
    P.quoteSupply S x k - ∑ i, (t i : ℝ) * width P.w (T i) =
      width P.w univ * gramMargin T t S x k ht hs p := by
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with zero | pos
  · simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total zero.symm]
  have supply (i : I) : (x i : ℝ) * width P.w (S i) / width P.w univ =
      (x i : ℝ) * gaussianWidth (S i) (hs i) p := by
    rw [scale (S i) (hs i),mul_left_comm,mul_div_cancel_left₀ _ pos.ne']
  have demand (i : A) : (t i : ℝ) * width P.w (T i) =
      width P.w univ * ((t i : ℝ) * gaussianWidth (T i) (ht i) p) := by
    rw [scale (T i) (ht i),mul_left_comm]
  simp only [Cuts.quoteSupply,gramMargin,sumPrice,pos.ne',one_ne_zero,if_false,div_one,
    one_mul,supply,demand,← mul_sum]
  ring

include ht hs in
theorem gram_margin_min :
    ∃ P : Cuts (Fin 4), GramFull P ∧ width P.w univ = 1 ∧
      ∀ Q : Cuts (Fin 4), GramFull Q →
        width Q.w univ * (P.quoteSupply S x k - ∑ i, (t i : ℝ) * width P.w (T i)) ≤
          Q.quoteSupply S x k - ∑ i, (t i : ℝ) * width Q.w (T i) := by
  obtain ⟨p,hp,least⟩ := gramUnit_compact.exists_isMinOn gramUnit_nonempty
    (gram_margin_continuous T t S x k ht hs).continuousOn
  obtain ⟨P,w,_⟩ := hilbert_cuts p
  have eval (s : Finset (Fin 4)) (h : s.Nonempty) : width P.w s = gaussianWidth s h p :=
    (w s h).trans (hilbert_realization s h p p (fun _ _ => rfl))
  have one := (eval _ univ_nonempty).trans hp.2
  refine ⟨P,gram_full_of_hilbert P p w,one,?_⟩
  intro Q full
  rcases (width_nonneg Q.w Q.nn univ).eq_or_lt with zero | pos
  · simp [Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total zero.symm]
  obtain ⟨q,hq,scale⟩ := gramUnit_normalize Q full pos
  rw [gram_margin_scale T t S x k ht hs Q q scale,
    gram_margin_scale T t S x k ht hs P p (fun s h => by rw [one,one_mul,eval s h]),
    one,one_mul]
  exact mul_le_mul_of_nonneg_left (least hq) pos.le

#print axioms gram_margin_continuous
#print axioms gram_margin_scale
#print axioms gram_margin_min
end ATG.Geo
