import GeoFlat

/-! Two adjacent unit intervals have equal widths. Their sum of cut
prices agrees with the desired target values, but the two indicated
supply measurements rule out every nonnegative common scale. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Real
open scoped Classical

theorem incompatible : ¬ ∃ a : ℝ, 0 ≤ a ∧
    sumPrice (fun _ : Bool => 1) (fun _ => 0) a = 2 ∧
    sumPrice (fun _ : Bool => 1) (fun _ => 2) a = 2 * bits 5 := by
  rintro ⟨a,ha,zero,two⟩
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have ea : a = 2 := by
    rcases ha.eq_or_lt with h|h
    · rw [← h,sumPrice,if_pos rfl] at zero
      norm_num at zero
    rw [sumPrice,if_neg h.ne'] at zero
    norm_num [div_self hlog.ne'] at zero
    exact zero
  have bound : 2 < bits 5 := by
    rw [← show bits (2^2) = 2 by simpa using bits_pow 2]
    unfold bits
    exact div_lt_div_of_pos_right (log_lt_log (by norm_num) (by norm_num)) hlog
  rw [ea,sumPrice,if_neg (by norm_num : (2:ℝ) ≠ 0)] at two
  have eq : log 4 / log 2 = 2 := by simpa using bits_pow 2
  norm_num [eq] at two
  linarith

def adjacent (i : Bool) : Finset (Fin 3) := if i then {1,2} else {0,1}

def adjacentPrice (X : Based (Fin 3)) : ℝ := price {0} X + price {2} X

private theorem left_cross (j : Bool) : Cross {0} (adjacent j) ↔ j = false := by
  cases j <;> simp [Cross,adjacent]

private theorem right_cross (j : Bool) : Cross {2} (adjacent j) ↔ j = true := by
  cases j <;> simp [Cross,adjacent]

theorem adjacent_target (t : Bool → ℕ) :
    adjacentPrice (target adjacent t) = ∑ i, (t i : ℝ) * 1 := by
  simp [adjacentPrice,price_target,left_cross,right_cross,add_comm]

theorem adjacent_supply (n k : ℕ) :
    adjacentPrice (supply adjacent (fun _ => n) k) = 2 * (bits (2^n+1) + k) := by
  have left : Cross {0} (univ : Finset (Fin 3)) :=
    ⟨⟨0,mem_univ _,by simp⟩,1,mem_univ _,by decide⟩
  have right : Cross {2} (univ : Finset (Fin 3)) :=
    ⟨⟨2,mem_univ _,by simp⟩,1,mem_univ _,by decide⟩
  rw [adjacentPrice,price_supply _ _ left,price_supply _ _ right]
  simp [branches,left_cross,right_cross,two_mul,add_comm]

theorem adjacent_not_flat : ¬ ∃ F : Flat adjacent (fun _ => 1) 2, F.H = adjacentPrice := by
  rintro ⟨F,hF⟩
  have eq (n : ℕ) := F.on_supply (fun _ => n) 0
  simp only [hF,adjacent_supply,Nat.cast_zero,zero_mul,add_zero] at eq
  apply incompatible
  refine ⟨F.scale,F.nonneg,?_,?_⟩
  · rw [← eq 0,show (2:ℕ)^0+1 = 2^1 from rfl,bits_pow]
    norm_num
  · rw [← eq 2]
    norm_num

#print axioms incompatible
#print axioms adjacent_target
#print axioms adjacent_supply
#print axioms adjacent_not_flat
end ATG.Geo
