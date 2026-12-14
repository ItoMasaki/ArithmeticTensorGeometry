import PrecisionSlice

/-! High-precision limits for a growing diagonal on two terminal legs
and arbitrary additional words. The price maximizes the actual rank
of an explicit signed restriction, with no prescribed cost bound. -/
noncomputable section
namespace ATG.Slice
open ATG.Signed ATG.Dyadic ATG.Modular ATG.MatrixSpectrum
open Matrix Finset Real Filter Asymptotics

section
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
  {D : ι → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  (w : X → Word D) (Z : Matrix (X × X) (Word D) ℝ)

def bestRank : ℕ := univ.sup (fun s => (reduce w s Z).rank)

def slicePrice (δ : ℝ) : ℝ := logRank δ (bestRank w Z)

theorem best_rank_le : bestRank w Z ≤ Fintype.card X :=
  Finset.sup_le (fun _ _ => rank_le_card_width _)

theorem rank_le_best (s : Draw D) : (reduce w s Z).rank ≤ bestRank w Z :=
  le_sup (f := fun s => (reduce w s Z).rank) (mem_univ s)

theorem best_realized (δ : ℝ) (positive : 0 < bestRank w Z) :
    ∃ s : Draw D, LocalMaps.Restriction (sites ι) (input Z) (output ι (reduce w s Z)) ∧
      ∃ nz : reduce w s Z ≠ 0, slicePrice w Z δ = optimum δ (reduce w s Z) nz := by
  obtain ⟨s,_,eq⟩ := exists_mem_eq_sup (s := univ) univ_nonempty (fun s => (reduce w s Z).rank)
  have hn : reduce w s Z ≠ 0 := by
    intro hz
    rw [bestRank,eq,hz,rank_zero] at positive
    exact lt_irrefl _ positive
  refine ⟨s,reduce_restriction w s _,hn,?_⟩
  rw [optimum_eq,slicePrice,bestRank,eq]

theorem le_slice_price {δ : ℝ} (hd : 0 ≤ δ) (s : Draw D) (nz : reduce w s Z ≠ 0) :
    optimum δ (reduce w s Z) nz ≤ slicePrice w Z δ := by
  rw [optimum_eq]
  have pos := (rankPoint ℝ).positive _ nz
  rw [Spectrum.unique] at pos
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (log_le_log pos
      (Nat.cast_le.mpr (rank_le_best w Z s))) (log_pos (by norm_num)).le) hd
end

section
variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]
  [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)] {N : ℕ → ℕ}

/-- Superexponential accuracy beats exponential ambient growth. -/
theorem energy_small (E : ∀ n, Matrix (X n) (Y n) ℝ) (grow : Tendsto N atTop atTop)
    (size : (fun n => log (Fintype.card (X n × Y n) : ℝ)) =O[atTop] (fun n => (N n:ℝ)))
    (error : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ x y, |E n x y| ≤ exp (-c * N n)) :
    ∀ᶠ n in atTop, energy (E n) ≤ (1/4:ℝ)^2 := by
  obtain ⟨K,hK,hsize⟩ := size.exists_pos
  filter_upwards [hsize.bound,error (K+4) (by positivity),
    grow.eventually (eventually_ge_atTop 1)] with n hr he hn
  let r := (Fintype.card (X n × Y n) : ℝ)
  have hp : 0 < r := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : 1 ≤ r := by unfold r; exact_mod_cast Fintype.card_pos
  have hn' : (1:ℝ) ≤ N n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N n))] at hr
  have small (x y) : |E n x y| ≤ (1/4:ℝ)/r := by
    apply (he x y).trans
    rw [← log_le_log_iff (exp_pos _) (by positivity : (0:ℝ) < (1/4:ℝ)/r),
      log_exp,log_div (by norm_num) hp.ne',one_div,log_inv]
    change |log r| ≤ K * N n at hr
    linarith only [(le_abs_self _).trans hr,hn',
      log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  apply le_trans (b := ∑ _ : Y n, ∑ _ : X n, ((1/4:ℝ)/r)^2)
  · exact sum_le_sum fun y _ => sum_le_sum fun x _ => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (small x y) 2
  rw [sum_comm, ← Fintype.sum_prod_type (fun _ : X n × Y n => ((1/4:ℝ)/r)^2)]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  change r * ((1/4:ℝ)/r)^2 ≤ _
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith
end

#print axioms best_realized
#print axioms energy_small

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
  {D : ℕ → ι → Type} [∀ i j, Fintype (D i j)] [∀ i j, DecidableEq (D i j)]
  [∀ i j, Nonempty (D i j)] {N : ℕ → ℕ}
  (w : ∀ i, X i → Word (D i))

theorem ordinary_limit (Z : ∀ i, Matrix (X i × X i) (Word (D i)) ℝ)
    (grow : Tendsto N atTop atTop)
    (size : (fun i => log (Fintype.card ((X i × X i) × Word (D i)) : ℝ))
      =O[atTop] (fun i => (N i:ℝ)))
    (err : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, ∀ x v,
      |(lift (w i) (1 : Matrix (X i) (X i) ℝ) - Z i) x v| ≤ exp (-c * N i)) :
    ∀ᶠ i in atTop, bestRank (w i) (Z i) = Fintype.card (X i) := by
  filter_upwards [energy_small _ grow size err] with i hi
  obtain ⟨s,_,_,eq,_⟩ := precise_ordinary (w i) 1 (Z i)
    (hi.trans_lt (by norm_num))
  exact le_antisymm (best_rank_le _ _) (eq.symm.trans_le (rank_le_best _ _ s))

theorem grid_limit {δ : ℝ} (hd : 0 ≤ δ) {u : ℕ} (hu : 2 ≤ u) {b q : ℕ → ℕ}
    (A H : ∀ i, Matrix (X i × X i) (Word (D i)) ℤ)
    (grow : Tendsto N atTop atTop)
    (size : (fun i => log (Fintype.card ((X i × X i) × Word (D i)) : ℝ))
      =O[atTop] (fun i => (N i:ℝ)))
    (hq : ∀ᶠ i in atTop, 1 ≤ q i)
    (den : (fun i => log (2+(b i:ℝ))) =o[atTop] (fun i => (N i:ℝ)))
    (err : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, ∀ x v,
      |(lift (w i) (1 : Matrix (X i) (X i) ℝ) -
        Radix.perturbed u (A i) (H i) (b i) (q i)) x v| ≤ exp (-c * N i)) :
    (fun i => max 0 (logRank δ (Fintype.card (X i)) -
      slicePrice (w i) (Radix.scaled u (A i) (b i)) δ)) =o[atTop] (fun i => (N i:ℝ)) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound' ?_) (den.const_mul_left (3*δ/log 2))
  filter_upwards [energy_small _ grow size err,hq] with i hi hiq
  have one : (1:ℝ) ≤ Fintype.card (X i) := by exact_mod_cast Fintype.card_pos
  obtain ⟨s,_,nz,le⟩ := precise_grid (w i) hu hiq hd (A i) (H i) (b := b i)
    (hi.trans (le_mul_of_one_le_right (sq_nonneg _) one))
  have cost := le_slice_price (w i) _ hd s nz
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have lower := log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 2 + b i by linarith [Nat.cast_nonneg (α := ℝ) (b i)])
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _),Real.norm_eq_abs]
  refine le_trans (max_le (mul_nonneg (by positivity) (hp.le.trans lower)) ?_) (le_abs_self _)
  rw [div_mul_eq_mul_div]
  rw [← mul_div_assoc] at le
  have h : logRank δ (Fintype.card (X i)) - slicePrice (w i) (Radix.scaled u (A i) (b i)) δ ≤
      δ * log (2+(b i:ℝ)) / log 2 + 2*δ := by linarith only [le,cost]
  apply h.trans
  rw [le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [mul_le_mul_of_nonneg_left lower hd]
end

#print axioms ordinary_limit
#print axioms grid_limit
end ATG.Slice
