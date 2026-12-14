import Truncation

/-! The discarded terms reuse the same signed permutations. A second-moment
estimate for each term suffices, without independence between the terms. -/
noncomputable section
namespace ATG.Modular
open Finset Real

variable {Ω C : Type} [Fintype Ω] [Nonempty Ω] [Fintype C]

/-- Triangle bound for the root mean square Frobenius norm, in squared form. -/
theorem rms_triangle {I : Type} (s : Finset I) (V : I → Ω → C → ℝ) (r : I → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (bound : ∀ i ∈ s, (∑ ω, ∑ c, (V i ω c)^2) / (Fintype.card Ω : ℝ) ≤ (r i)^2) :
    (∑ ω, ∑ c, (∑ i ∈ s, V i ω c)^2) / (Fintype.card Ω : ℝ) ≤ (∑ i ∈ s, r i)^2 := by
  let v (i : I) (p : Ω × C) := V i p.1 p.2
  let d : ℝ := Fintype.card Ω
  have hd : 0 < d := by unfold d; positivity
  have h (i : I) (hi : i ∈ s) : √(∑ p, (v i p)^2) ≤ r i * √d := by
    apply sqrt_le_iff.mpr
    refine ⟨mul_nonneg (hr i hi) (sqrt_nonneg _), ?_⟩
    rw [mul_pow, sq_sqrt hd.le, Fintype.sum_prod_type]
    exact (div_le_iff₀ hd).mp (bound i hi)
  have step : ∑ p, (∑ i ∈ s, v i p)^2 ≤ (∑ i ∈ s, r i)^2 * d := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    refine (sum_mul_le_sqrt_mul_sqrt univ (v j) (v i)).trans ?_
    have hij := mul_le_mul (h j hj) (h i hi) (sqrt_nonneg _) (mul_nonneg (hr j hj) (sqrt_nonneg _))
    exact hij.trans_eq (by rw [mul_mul_mul_comm, mul_self_sqrt hd.le])
  apply (div_le_iff₀ hd).mpr
  rw [Fintype.sum_prod_type] at step
  exact step

#print axioms rms_triangle

/-- Sum over the discarded count classes and all position choices in each class. -/
def discarded (n m : ℕ) (V : (j : ℕ) → Fin (n.choose j) → Ω → C → ℝ) (ω : Ω) (c : C) :=
  ∑ j ∈ range (n+1), if m ≤ j then ∑ k, V j k ω c else 0

variable {e a scale : ℝ} {n m : ℕ}

theorem discard_rms (he : 0 ≤ e) (hs : 0 ≤ scale)
    (V : (j : ℕ) → Fin (n.choose j) → Ω → C → ℝ)
    (bound : ∀ j, j ≤ n → m ≤ j → ∀ k,
      (∑ ω, ∑ c, (V j k ω c)^2) / (Fintype.card Ω : ℝ) ≤ (scale * e^j * (1+e)^(n-j))^2) :
    (∑ ω, ∑ c, (discarded n m V ω c)^2) / (Fintype.card Ω : ℝ) ≤ (scale * tail e n m)^2 := by
  unfold tail discarded
  rw [mul_sum]
  apply rms_triangle (range (n+1))
    (fun j ω c => if m ≤ j then ∑ k, V j k ω c else 0)
    (fun j => scale * (if m ≤ j then e^j*(1+e)^(n-j)*(n.choose j : ℝ) else 0))
  · intro i _
    split <;> positivity
  · intro j hj
    by_cases h : m ≤ j
    · simp only [if_pos h]
      have step := rms_triangle univ (V j) (fun _ => scale * e^j * (1+e)^(n-j))
        (fun _ _ => by positivity)
        (fun k _ => bound j (Nat.le_of_lt_succ (mem_range.mp hj)) h k)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at step
      convert step using 2
      ring
    · simp [h]

#print axioms discard_rms

/-- Select one draw controlling the whole discarded tensor. -/
theorem discard_draw (he : 0 ≤ e) (hs : 0 ≤ scale) (ha : alpha e < a) (hm : a*n ≤ m)
    (V : (j : ℕ) → Fin (n.choose j) → Ω → C → ℝ)
    (bound : ∀ j, j ≤ n → m ≤ j → ∀ k,
      (∑ ω, ∑ c, (V j k ω c)^2) / (Fintype.card Ω : ℝ) ≤ (scale * e^j * (1+e)^(n-j))^2) :
    ∃ ω, ∑ c, (discarded n m V ω c)^2 ≤ (scale * exp (-((a-alpha e)*log 2)*n))^2 := by
  let t := (scale * exp (-((a-alpha e)*log 2)*n))^2
  have ht : 0 ≤ tail e n m := by
    unfold tail
    apply sum_nonneg
    intro i _
    split <;> positivity
  have h := (discard_rms he hs V bound).trans
    (pow_le_pow_left₀ (mul_nonneg hs ht)
      (mul_le_mul_of_nonneg_left (tail_rate he ha hm).1 hs) 2)
  have hh : (∑ ω, ∑ c, (discarded n m V ω c)^2) ≤ ∑ _ : Ω, t := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (Fintype.card Ω : ℝ))).mp h
  obtain ⟨ω, _, hw⟩ := exists_le_of_sum_le univ_nonempty hh
  exact ⟨ω, hw⟩

/-- The same choice works for every boundary coordinate. -/
theorem discard_entry (he : 0 ≤ e) (hs : 0 ≤ scale) (ha : alpha e < a) (hm : a*n ≤ m)
    (V : (j : ℕ) → Fin (n.choose j) → Ω → C → ℝ)
    (bound : ∀ j, j ≤ n → m ≤ j → ∀ k,
      (∑ ω, ∑ c, (V j k ω c)^2) / (Fintype.card Ω : ℝ) ≤ (scale * e^j * (1+e)^(n-j))^2) :
    ∃ ω, ∀ c, |discarded n m V ω c| ≤ scale * exp (-((a-alpha e)*log 2)*n) := by
  obtain ⟨ω, hw⟩ := discard_draw he hs ha hm V bound
  refine ⟨ω, fun c => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (single_le_sum (f := fun i => (discarded n m V ω i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ c)).trans hw

#print axioms discard_draw
#print axioms discard_entry

/-- Explicit threshold for arbitrary decay rate B per boundary unit.
The draw may depend on the box. The bound is simultaneous over all coordinates. -/
theorem discard_boundary {R N : ℕ} {A K B : ℝ}
    (he : 0 ≤ e) (ha : alpha e < a) (hn : n = R*N) (hm : a*n ≤ m)
    (bits : A ≤ K*N) (large : (K/2+B)/(a-alpha e) ≤ R)
    (V : (j : ℕ) → Fin (n.choose j) → Ω → C → ℝ)
    (bound : ∀ j, j ≤ n → m ≤ j → ∀ k,
      (∑ ω, ∑ c, (V j k ω c)^2) / (Fintype.card Ω : ℝ) ≤
        ((2:ℝ)^(A/2) * e^j * (1+e)^(n-j))^2) :
    ∃ ω, ∀ c, |discarded n m V ω c| ≤ (2:ℝ)^(-B*N) := by
  obtain ⟨ω, hw⟩ := discard_entry he (by positivity : 0 ≤ (2:ℝ)^(A/2)) ha hm V bound
  refine ⟨ω, fun c => (hw c).trans ?_⟩
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← exp_add, exp_le_exp, hn, Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr ha)).mp large)
    (Nat.cast_nonneg (α := ℝ) N)
  have h₂ := (log_pos (by norm_num : (1:ℝ) < 2)).le
  linarith only [mul_le_mul_of_nonneg_right h h₂, mul_le_mul_of_nonneg_right bits h₂]

#print axioms discard_boundary
end ATG.Modular
