import LiftSharedProof

/-! Direct bounds for one full shared label of arbitrary positive cardinality.
The price below is the rank of an actual cut, at unit width. No choice of
flat or spectral comparison principle is required. -/
noncomputable section
namespace ATG.Lift.Shared
open ATG.Precision ATG.ModOrder Filter Asymptotics

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [RCLike K]
  {lattice : Bool} {D h q : ℕ}

abbrev fullLabel (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  labels (sites ι) (fun _ => d)

/-- Keep exactly the columns at which all sites other than the row
site read the same symbol. The alphabet size need not be a power of two. -/
theorem rank_lower (i₀ : ι) {d : ℕ} (Z : Data K (fullLabel ι d).axis)
    (hd : 0 < d) (base : 2 ≤ D) (hq : 0 < q) (tiny : 4*d ≤ 2^q)
    (err : ∀ u, Noise lattice D h q ((fullLabel ι d).entries u) (Z u)) :
    d ≤ 4*(2 + (if lattice then h else 0))*(matrix i₀ Z).rank := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  let row (a : Fin d) : (fullLabel ι d).axis i₀ := fun _ _ => a
  let col (b : Fin d) : Columns i₀ (fullLabel ι d).axis := fun _ _ _ => b
  let M := (matrix i₀ Z).submatrix row col
  have noise (a b : Fin d) : Noise lattice D h q (if a=b then 1 else 0) (M a b) := by
    let u := combine (A := (fullLabel ι d).axis) i₀ (row a) (col b)
    have eq : Agree (sites ι) (fun _ => d) u ↔ a=b := by
      constructor
      · intro agree
        obtain ⟨j,hj⟩ := exists_ne i₀
        simpa [u,combine,row,col,hj] using agree () i₀ j (Finset.mem_univ _) (Finset.mem_univ _)
      · rintro rfl p i j hi hj
        have get (k : ι) (hk : k ∈ sites ι p) : u k p hk = a := by
          by_cases h : k = i₀
          · subst k; simp [u,combine,row]
          · simp [u,combine,col,h]
        exact (get i hi).trans (get j hj).symm
    have entry : (fullLabel ι d).entries u = if a=b then 1 else 0 := by
      simp only [fullLabel,labels,eq]
    rw [← entry]
    exact err u
  apply le_trans _ (Nat.mul_le_mul_left _ (subrank (matrix i₀ Z) row col))
  rw [← Fintype.card_fin d] at tiny
  apply (Fintype.card_fin d).symm.trans_le
  cases lattice
  · exact clean_over tiny M noise
  · exact noisy_over base hq (tiny.trans (Nat.pow_le_pow_left base _)) M noise

#print axioms rank_lower

private theorem log_loss {r d : ℕ} (pos : 0 < d)
    (lb : d ≤ 4*(2 + (if lattice then h else 0))*r) :
    bits d ≤ bits r + charge lattice h + 3 := by
  have hr : 0 < r := by
    by_contra! hz
    rw [show r = 0 by omega,mul_zero] at lb
    omega
  have logb := Real.log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr lb)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at logb
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hdiv := div_le_div_of_nonneg_right logb hp.le
  rw [add_div,add_div,mul_div_cancel_right₀ _ hp.ne'] at hdiv
  unfold charge bits
  cases lattice <;> norm_num [hp.ne'] at hdiv ⊢ <;> linarith

private theorem enough_bits {d n : ℕ → ℕ}
    (hd : ∀ m, 0 < d m) (grow : Tendsto n atTop atTop)
    (growth : (fun m => bits (d m)) =O[atTop] (fun m => (n m : ℝ))) :
    ∃ p : ℕ, ∀ᶠ m in atTop, 0 < p * n m ∧ 4*d m ≤ 2^(p*n m) := by
  obtain ⟨C,_,bound⟩ := growth.exists_pos
  obtain ⟨a,ha⟩ := exists_nat_gt C
  refine ⟨a+2,?_⟩
  filter_upwards [grow.eventually_ge_atTop 1,bound.bound] with m hm hb
  have pos : 0 < (d m : ℝ) := Nat.cast_pos.mpr (hd m)
  rw [Real.norm_of_nonneg (bits_nonneg _ (hd m)),Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  have le : (d m : ℝ) ≤ 2^(a*n m) := by
    apply (Real.log_le_log_iff pos (by positivity)).mp
    rw [Real.log_pow,Nat.cast_mul]
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp
    exact hb.trans (mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg _))
  refine ⟨Nat.mul_pos (by omega) hm,?_⟩
  rw [add_mul,pow_add,mul_comm (4:ℕ)]
  exact Nat.mul_le_mul (by exact_mod_cast le) (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ 2*n m by omega))

/-- Width-one asymptotic bound for arbitrary positive alphabets.
For ordinary noise the charge vanishes, and for grid noise it is the
binary logarithm of the shifted denominator exponent. -/
theorem rank_limit (i₀ : ι) {d n h : ℕ → ℕ} (Z : ∀ m, Data K (fullLabel ι (d m)).axis)
    (hd : ∀ m, 0 < d m) (grow : Tendsto n atTop atTop)
    (growth : (fun m => bits (d m)) =O[atTop] (fun m => (n m : ℝ))) (base : 2 ≤ D)
    (err : ∀ p : ℕ, ∀ᶠ m in atTop, ∀ u, Noise lattice D (h m) (p*n m)
      ((fullLabel ι (d m)).entries u) (Z m u)) :
    (fun m => max 0 (bits (d m) - (bits (matrix i₀ (Z m)).rank + charge lattice (h m))))
      =o[atTop] (fun m => (n m : ℝ)) := by
  obtain ⟨p,hp⟩ := enough_bits hd grow growth
  refine IsLittleO.of_bound fun ε he => ?_
  have limit : Tendsto (fun m => (n m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  filter_upwards [hp,err p,limit.eventually_ge_atTop (3/ε)] with m hm small hε
  have le := log_loss (hd m) (rank_lower i₀ (Z m) (hd m) base hm.1 hm.2 small)
  rw [Real.norm_of_nonneg (le_max_left _ _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact le_trans (max_le (by norm_num) (sub_le_iff_le_add'.mpr le)) ((div_le_iff₀' he).mp hε)

#print axioms rank_limit
end ATG.Lift.Shared
