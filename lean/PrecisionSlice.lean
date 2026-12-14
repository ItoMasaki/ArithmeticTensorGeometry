import SliceBound

/-! High precision on two distinguished terminals with any number of
other legs determined by the first terminal. The price is the actual
spectral optimum of a two-terminal restriction. -/
noncomputable section
namespace ATG.Slice
open ATG.Signed ATG.Dyadic ATG.Modular ATG.MatrixSpectrum ATG.Flux
open Matrix Finset Real

variable {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
  {D : ι → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  (w : X → Word D)

/-- The denominator costs at most two bits plus the logarithm
of its shifted exponent, independent of the auxiliary word count. -/
private theorem toll_eq (δ : ℝ) (b : ℕ) :
    Code.toll δ b = δ * (log (2+(b:ℝ)) / log 2) + 2*δ := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  rw [Code.toll,log_mul (by norm_num) (by positivity),show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  field_simp
  ring

variable {r t : ℕ} {T : Matrix X Y ℝ}

/-- Each disjoint identity block must pay at least one unit of squared
residual to lose one unit of rank. -/
theorem rank_of_blocks (B : Blocks T r t) (Z : Matrix X Y ℝ)
    (err : energy (T-Z) < (t:ℝ)) : r ≤ Z.rank := by
  classical
  let E := T-Z
  have agg : ∑ u, energy (E.submatrix (B.rows u) (B.cols u)) ≤ energy E := by
    simpa only [Fintype.sum_prod_type,energy,submatrix_apply] using
      sum_restrict B.disjoint (fun p => (E p.2 p.1)^2) (fun _ => sq_nonneg _)
  simp only [E,submatrix_sub,Pi.sub_apply,B.identity] at agg
  by_contra! fail
  have loss : (t:ℝ) ≤ ∑ u, energy (1 - Z.submatrix (B.rows u) (B.cols u)) := by
    calc
      (t:ℝ) = ∑ _ : Fin t, (1:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun u _ => ?_
        have hl := rank_loss (Z.submatrix (B.rows u) (B.cols u))
        rw [Fintype.card_fin] at hl
        have sub := (subrank Z (B.rows u) (B.cols u)).trans_lt fail
        have h : ((Z.submatrix (B.rows u) (B.cols u)).rank : ℝ) + 1 ≤ r := by
          exact_mod_cast sub
        linarith
  exact not_le_of_gt err (loss.trans agg)

theorem precise_grid_blocks (B : Blocks T r t) (hr : 0 < r)
    {u b q : ℕ} (hu : 2 ≤ u) (hq : 1 ≤ q) {δ : ℝ} (hd : 0 ≤ δ)
    (A H : Matrix (X × Y) (Word D) ℤ)
    (err : energy (lift w T - Radix.perturbed u A H b q) ≤
      (1/4:ℝ)^2 * energy (lift w T)) :
    ∃ s : Draw D, LocalMaps.Restriction (sites ι) (input (Radix.scaled u A b))
        (output ι (reduce w s (Radix.scaled u A b))) ∧
      ∃ nz : reduce w s (Radix.scaled u A b) ≠ 0,
      logRank δ r ≤ optimum δ (reduce w s (Radix.scaled u A b)) nz +
        δ * (log (2+(b:ℝ)) / log 2) + 2*δ := by
  obtain ⟨s,le⟩ := good w (lift w T - Radix.perturbed u A H b q)
  have small := le.trans err
  rw [difference,perturbed,lift_energy] at small
  have bound := linear_denominator_loss hq
    (Radix.robust_cut_rank u hu T B (reduceInt w s A) (reduceInt w s H) b q hq
      (1/4) (by norm_num) (by norm_num) small)
  have nz : Radix.scaled u (reduceInt w s A) b ≠ 0 := by
    intro hz
    rw [hz,rank_zero,Nat.cast_zero,mul_zero] at bound
    exact not_le_of_gt (Nat.cast_pos.mpr hr) bound
  refine ⟨s,reduce_restriction w s _,?_⟩
  rw [scaled]
  refine ⟨nz,?_⟩
  rw [optimum_eq,add_assoc,← toll_eq]
  exact Code.paid hd hr bound

theorem precise_ordinary_blocks (B : Blocks T r t) (hr : 0 < r) {δ : ℝ} (hd : 0 ≤ δ)
    (Z : Matrix (X × Y) (Word D) ℝ) (err : energy (lift w T - Z) < (t:ℝ)) :
    ∃ s : Draw D, LocalMaps.Restriction (sites ι) (input Z) (output ι (reduce w s Z)) ∧
      ∃ nz : reduce w s Z ≠ 0, logRank δ r ≤ optimum δ (reduce w s Z) nz := by
  obtain ⟨s,le⟩ := good w (lift w T - Z)
  have small := le.trans_lt err
  rw [difference] at small
  have rank := rank_of_blocks B (reduce w s Z) small
  have nz : reduce w s Z ≠ 0 := by
    intro hz
    rw [hz,rank_zero] at rank
    exact not_le_of_gt hr rank
  refine ⟨s,reduce_restriction w s _,nz,?_⟩
  rw [optimum_eq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr rank)) (log_pos (by norm_num)).le) hd

variable [DecidableEq X]

private def identityBlocks (X : Type) [Fintype X] [DecidableEq X] :
    Blocks (1 : Matrix X X ℝ) (Fintype.card X) 1 where
  positive := by decide
  rows _ := (Fintype.equivFin X).symm
  cols _ := (Fintype.equivFin X).symm
  disjoint := by
    intro p q eq
    exact Prod.ext (Subsingleton.elim _ _) (Prod.ext
      ((Fintype.equivFin X).symm.injective (congrArg Prod.fst eq))
      ((Fintype.equivFin X).symm.injective (congrArg Prod.snd eq)))
  identity := by
    intro i
    ext a b
    simp [one_apply]
  mass := by simp [energy,one_apply]

#print axioms rank_of_blocks
#print axioms precise_grid_blocks
#print axioms precise_ordinary_blocks

variable [Nonempty X]

theorem precise_grid {u b q : ℕ} (hu : 2 ≤ u) (hq : 1 ≤ q) {δ : ℝ} (hd : 0 ≤ δ)
    (A H : Matrix (X × X) (Word D) ℤ)
    (err : energy (lift w (1 : Matrix X X ℝ) - Radix.perturbed u A H b q) ≤
      (1/4:ℝ)^2 * Fintype.card X) :
    ∃ s : Draw D, LocalMaps.Restriction (sites ι) (input (Radix.scaled u A b))
        (output ι (reduce w s (Radix.scaled u A b))) ∧
      ∃ nz : reduce w s (Radix.scaled u A b) ≠ 0,
      logRank δ (Fintype.card X) ≤ optimum δ (reduce w s (Radix.scaled u A b)) nz +
        δ * (log (2+(b:ℝ)) / log 2) + 2*δ := by
  apply precise_grid_blocks w (identityBlocks X) Fintype.card_pos hu hq hd A H
  rw [lift_energy,(identityBlocks X).mass,Nat.cast_one,one_mul]
  exact err

theorem precise_ordinary (δ : ℝ) (Z : Matrix (X × X) (Word D) ℝ)
    (err : energy (lift w (1 : Matrix X X ℝ) - Z) < 1) :
    ∃ s : Draw D, LocalMaps.Restriction (sites ι) (input Z) (output ι (reduce w s Z)) ∧
      ∃ nz : reduce w s Z ≠ 0,
      (reduce w s Z).rank = Fintype.card X ∧
      logRank δ (Fintype.card X) = optimum δ (reduce w s Z) nz := by
  obtain ⟨s,le⟩ := good w (lift w (1 : Matrix X X ℝ) - Z)
  have small := le.trans_lt err
  rw [difference] at small
  have rank := le_antisymm (rank_le_card_width (reduce w s Z))
    (rank_of_blocks (identityBlocks X) _ (by simpa using small))
  have nz : reduce w s Z ≠ 0 := by
    intro hz
    rw [hz,rank_zero] at rank
    exact Fintype.card_pos.ne rank
  refine ⟨s,reduce_restriction w s _,nz,rank,?_⟩
  rw [optimum_eq,rank]

#print axioms precise_grid
#print axioms precise_ordinary

end ATG.Slice
