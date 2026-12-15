import GeoTarget

/-! The same numerical comparison passes on every real line but fails
for the widths of an equilateral triangle. This is a separation of price
inequalities only. No modular tensor comparison is assumed or asserted. -/
namespace ATG.Geo.TriangleGap
open ATG.Precision Finset Real

def edges (i : Fin 3) : Finset (Fin 3) :=
  if i = 0 then {0,1} else if i = 1 then {1,2} else {2,0}

theorem spanning (z : Fin 3 → ℝ) :
    ∃ i, width (line z).w univ ≤ width (line z).w (edges i) := by
  obtain ⟨a,_,lo⟩ := exists_mem_eq_inf' univ_nonempty z
  obtain ⟨b,_,hi⟩ := exists_mem_eq_sup' univ_nonempty z
  have cover : ∀ u v : Fin 3, ∃ i, u ∈ edges i ∧ v ∈ edges i := by decide
  obtain ⟨i,ha,hb⟩ := cover a b
  refine ⟨i,?_⟩
  rw [line_width _ _ univ_nonempty,line_width _ _ ⟨a,ha⟩,hi,lo]
  exact sub_le_sub (le_sup' z hb) (inf'_le z ha)

theorem one_branch {I : Type} [Fintype I] [Nonempty I]
    (W : I → ℝ) (x : I → ℕ) {d : ℝ} (hd : 0 ≤ d) (i : I) :
    (x i : ℝ) * W i ≤ sumPrice W x d := by
  rw [sumPrice]
  rcases hd.eq_or_lt with h|h
  · rw [if_pos h.symm]
    exact le_sup' (fun j => (x j : ℝ) * W j) (mem_univ i)
  rw [if_neg h.ne']
  let f := fun j => (2:ℝ)^((x j : ℝ) * W j / d)
  have pos (j : I) : 0 < f j := rpow_pos_of_pos (by norm_num) _
  have bound := log_le_log (pos i)
    (single_le_sum (f := f) (fun j _ => (pos j).le) (mem_univ i))
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right bound h₂.le) h.le)
  unfold f
  rw [log_rpow (by norm_num : (0:ℝ) < 2),
    mul_div_cancel_right₀ _ h₂.ne',mul_div_cancel₀ _ h.ne']

/-- On a line one edge spans the whole placement. The selector plus
that branch suffices if each branch can pay twice the per-edge demand. -/
theorem lines_of_min (z : Fin 3 → ℝ) (t k : ℕ) (x : Fin 3 → ℕ)
    (cover : ∀ i, t * 2 ≤ x i + k) :
    ∑ i, (t : ℝ) * width (line z).w (edges i) ≤ (line z).quoteSupply edges x k := by
  have triple := width_triple (line z).w 0 1 2
  rw [show ({0,1,2} : Finset (Fin 3)) = univ by decide] at triple
  have total : (∑ i, width (line z).w (edges i)) = 2 * width (line z).w univ := by
    rw [triple]
    norm_num [Fin.sum_univ_succ,edges,add_assoc,show (2 : Fin 3) ≠ 1 by decide]
  obtain ⟨i,hi⟩ := spanning z
  have nn := width_nonneg _ (line z).nn univ
  have le : (t : ℝ) * 2 ≤ (x i : ℝ) + k := by exact_mod_cast cover i
  rw [← mul_sum,total,← mul_assoc,Cuts.quoteSupply]
  refine (mul_le_mul_of_nonneg_right le nn).trans ?_
  rw [add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans
    (one_branch (fun j => width (line z).w (edges j)) x nn i)) le_rfl

theorem all_lines (z : Fin 3 → ℝ) :
    ∑ i, 3 * width (line z).w (edges i) ≤
      (line z).quoteSupply edges (fun _ => 6) 0 := by
  simpa using lines_of_min z 3 0 (fun _ => 6) (by decide)

/-- At unit edge widths the menu has normalized size 48, strictly
below the 64 required to cover nine units at scale 3/2. -/
theorem equilateral :
    sumPrice (fun _ : Fin 3 => 1) (fun _ => 6) (3/2) < 9 := by
  have four : (2:ℝ) ^ (4:ℝ) = 16 := by
    rw [show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num,rpow_natCast]
    norm_num
  have lt : log 48 / log 2 < 6 := by
    have six : log 64 / log 2 = 6 := by simpa using bits_pow 6
    exact (div_lt_div_of_pos_right (log_lt_log (by norm_num : (0:ℝ) < 48)
      (by norm_num : (48:ℝ) < 64)) (log_pos (by norm_num : (1:ℝ) < 2))).trans_eq six
  rw [sumPrice,if_neg (by norm_num : (3:ℝ) / 2 ≠ 0)]
  norm_num [four]
  linarith

#print axioms spanning
#print axioms one_branch
#print axioms lines_of_min
#print axioms all_lines
#print axioms equilateral
end ATG.Geo.TriangleGap
