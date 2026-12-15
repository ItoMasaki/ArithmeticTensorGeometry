import GeoFourTarget
import GeoTriangleGap

/-! The two internal edges can each carry 24 bits, and each of the four
crossing edges can carry 16. Every singleton mixture passes the numerical
test. Adding one balanced direction rules out the modular comparison. -/
noncomputable section
namespace ATG.Geo.FourExample
open ATG.Precision Finset Real
open scoped Classical

def edges : Fin 6 → Finset (Fin 4) := ![{0,1},{2,3},{0,2},{0,3},{1,2},{1,3}]

def load (a : Fin 6) : ℕ := if a < 2 then 24 else 16

def five : Cuts (Fin 4) where
  w L := (∑ i : Fin 4, if L = {i} then 1 else 0) + if L = {0,1} then 1 else 0
  nn L := add_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by split <;> norm_num)
  proper L no := by
    have good : ∀ i : Fin 4, Cross {i} univ := by unfold Cross; decide
    have ne (i) : L ≠ {i} := fun eq => no (eq.symm ▸ good i)
    have pair : L ≠ {0,1} := by rintro rfl; exact no (by unfold Cross; decide)
    simp [ne,pair]

theorem one : five.OneBalanced := by
  refine ⟨{0,1},rfl,by decide,fun L pos two => Or.inl ?_⟩
  have ne (i) : L ≠ {i} := by intro eq; simp [eq] at two
  by_contra h
  simp [five,ne,h] at pos

private theorem price_width (s : Finset (Fin 4)) :
    width five.w s = (∑ i : Fin 4, if Cross {i} s then 1 else 0) +
      if Cross {0,1} s then 1 else 0 := by
  rw [width,← sum_filter]
  simp only [five,sum_add_distrib]
  rw [sum_comm]
  simp [sum_ite_eq',mem_filter]

theorem five_gap : five.quoteSupply edges load 0 < ∑ i, 4 * width five.w (edges i) := by
  have edge (i) : width five.w (edges i) = if i < 2 then 2 else 3 := by
    rw [price_width,Fin.sum_univ_four]
    fin_cases i <;> simp +decide [Cross,edges] <;> norm_num
  have scale : width five.w univ = 5 := by
    rw [price_width,Fin.sum_univ_four]
    norm_num [show ∀ i : Fin 4, Cross {i} univ from by unfold Cross; decide,
      show Cross ({0,1} : Finset (Fin 4)) univ from by unfold Cross; decide]
  have demand : ∑ i, 4 * width five.w (edges i) = 64 := by
    simp +decide [Fin.sum_univ_succ,edge]
    norm_num
  obtain ⟨i,hi⟩ := supply_cost (fun i => width five.w (edges i)) load 5 (by norm_num)
  have branch : (load i : ℝ) * width five.w (edges i) = 48 := by
    rw [edge,load]
    split <;> norm_num
  have small : log 6 / log 2 < 3 := by
    have three : log 8 / log 2 = 3 := by simpa using bits_pow 3
    exact (div_lt_div_of_pos_right (log_lt_log (by norm_num : (0:ℝ) < 6)
      (by norm_num : (6:ℝ) < 8)) (log_pos (by norm_num : (1:ℝ) < 2))).trans_eq three
  rw [demand,Cuts.quoteSupply,scale,sumPrice,if_neg (by norm_num : (5:ℝ) ≠ 0)]
  rw [branch,Fintype.card_fin] at hi
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,zero_mul,add_zero] at hi ⊢
  linarith

theorem obstruction : ¬ (target edges (fun _ => 4) ≤ supply edges load 0) := by
  intro rel
  apply not_le_of_gt five_gap
  simpa only [Nat.cast_ofNat] using four_target five edges one (fun _ => 4) load 0 rel

/-- Each singleton crosses three edges and exactly one internal edge.
The larger internal branch alone then pays the entire target price. -/
theorem singletons_pass (P : Cuts (Fin 4)) (single : P.SingletonCuts) :
    ∑ i, 4 * width P.w (edges i) ≤ P.quoteSupply edges load 0 := by
  have total : ∑ i, 4 * width P.w (edges i) =
      12 * (width P.w (edges 0) + width P.w (edges 1)) := by
    simp only [width,mul_sum,← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun L _ => ?_
    rcases (P.nn L).eq_or_lt with h|h
    · simp [← h]
    obtain ⟨a,same⟩ := single L h
    simp only [← same]
    fin_cases a <;> simp +decide [Fin.sum_univ_succ,Cross,edges] <;> ring
  have branch (i : Fin 6) (hi : i < 2) : 24 * width P.w (edges i) ≤ P.quoteSupply edges load 0 := by
    simpa only [load,if_pos hi,Cuts.quoteSupply,Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero]
      using TriangleGap.one_branch (fun a => width P.w (edges a)) load
        (width_nonneg _ P.nn univ) i
  rw [total]
  linarith only [branch 0 (by decide),branch 1 (by decide)]

#print axioms one
#print axioms obstruction
#print axioms singletons_pass
end ATG.Geo.FourExample
