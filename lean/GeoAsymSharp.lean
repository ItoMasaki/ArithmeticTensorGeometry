import GeoAsymOptimal
import GeoAsymSplit
import GeoAsymLine
import GeoRmsSharp

/-! Closed forms for three classes of inputs. These are identities
for the global geometric minimum, including both idle branches. -/
noncomputable section
namespace ATG.Geo
open Finset Real

variable (d : Fin 4 → ℕ) (k : ℕ) {a b : ℝ}

theorem asym_opt_eq (ha : 0 ≤ a) (hb : 0 ≤ b) {m : ℝ} {x : Fin 6 → ℝ}
    (hx : FrameValid x) (eq : asymPrice d k a b (frameDistance x) = m)
    (lower : ∀ P : Cuts (Fin 4), GramFull P → 0 < width P.w univ →
      m ≤ asymPrice d k a b (fun i j => cutDistance P i j / width P.w univ)) :
    asymOpt d k a b = m := by
  obtain ⟨y,hy,ey,least⟩ := asym_minimum d k ha hb
  obtain ⟨P,full,pos,h⟩ := frame_realization hy
  refine le_antisymm ((least x hx).trans_eq eq) ?_
  rw [← ey,framePrice,h]
  exact lower P full pos

theorem asym_split_optimal (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : max (d 0 * 2 ^ d 0) (d 3 * 2 ^ d 3) ≤ min (d 1) (d 2)) :
    asymOpt d k a b = splitMargin d k a b := by
  obtain ⟨hx,_,eq⟩ := asym_split_witness d k a b
  exact asym_opt_eq d k ha hb hx eq (fun P _ pos => asym_split_bound P pos d k ha hb hd)

theorem asym_split_reverse_optimal (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : max (d 1 * 2 ^ d 1) (d 2 * 2 ^ d 2) ≤ min (d 0) (d 3)) :
    asymOpt d k a b = splitMargin (splitFlip d) k a b := by
  obtain ⟨hx,_,eq⟩ := asym_split_reverse_witness d k a b
  exact asym_opt_eq d k ha hb hx eq (fun P _ pos => asym_split_reverse_bound P pos d k ha hb hd)

theorem asym_line_optimal (ha : 0 ≤ a) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (opt : let w := asymSlope d (asymLineSides x y)
           asymLinePair x (w 0) (w 2) ∧ asymLinePair y (w 1) (w 3) ∧
             |min (w 0) (w 2) - min (w 1) (w 3)| ≤ a) :
    asymOpt d k a 0 = (k:ℝ) + log (asymMass d (asymLineSides x y)) / log 2 - a := by
  rw [← asym_line_value d k a hx hy]
  exact asym_opt_eq d k ha le_rfl (asym_line_frame hx hy).1 rfl
    (fun P _ pos => asym_line_bound P pos d k a hx hy opt)

theorem asym_equal_optimal (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℕ)
    (hc : 8 ≤ c) (slope : sideSlope a b c) :
    asymOpt (fun _ => c) k a b = sideMargin a b c k := by
  have bits : asymBits (fun _ => c) = sideBits c := by
    funext i
    fin_cases i <;> simp +decide [asymBits,sideBits]
  have eq (m : ℝ) : m ≤ asymOpt (fun _ => c) k a b ↔ m ≤ sideMargin a b c k := by
    rw [← asym_bound_iff _ k ha hb,AsymBound,bits,side_margin_iff a b ha hb c k hc slope]
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

#print axioms asym_opt_eq
#print axioms asym_split_optimal
#print axioms asym_split_reverse_optimal
#print axioms asym_line_optimal
#print axioms asym_equal_optimal
end ATG.Geo
