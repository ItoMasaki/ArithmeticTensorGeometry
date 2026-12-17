import ModularSeed
import ModularSegment

/-! Criteria for realizing the calibrated modular point of v0.8.12.
A single point must approximate every support on a given grid at once.
The accuracy is allowed to vary after fixing the grid. -/
noncomputable section
namespace ATG.Geo
open ATG.Precision ATG.Precision.ModularPoint Finset Filter

theorem pair_reflects : ReflectsStrict Bool := by
  intro X Y strict
  obtain ⟨P⟩ := point_nonempty Bool
  have h := (strict P).le
  rw [P.pair_value,P.pair_value] at h
  exact (bool_rel_iff X Y).mpr (Nat.cast_le.mp h)

def gridQuote (m : ℕ) (a : MenuLabel (GridSite m)) :=
  menuWidth (gridPlacement m) a / hilbertWidth univ univ_nonempty (gridPlacement m)

def gridTensor (m : ℕ) (a : MenuLabel (GridSite m)) :=
  diag (fullMenu _ a) 1

theorem gridPoint_iff_price (m : ℕ) :
    GridPoint m ↔ ∃ P : ModularPoint (GridSite m),
      ∀ a, P.price (fullMenu _ a) = gridQuote m a := by
  unfold GridPoint
  simp only [diag_iff,gridQuote]

def ApproxGrid (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ModularPoint (GridSite m),
    ∀ a, |P.price (fullMenu _ a) - gridQuote m a| < ε

theorem gridPoint_iff_approx (m : ℕ) : GridPoint m ↔ ApproxGrid m := by
  constructor
  · intro h ε he
    obtain ⟨P,law⟩ := (gridPoint_iff_price m).mp h
    exact ⟨P,fun a => by rw [law,sub_self,abs_zero]; exact he⟩
  intro approx
  by_contra fail
  obtain ⟨_,σ,pos,hit⟩ := finite_gap (gridTensor m) (fun a => (2:ℝ)^gridQuote m a) fail
  let ε := Real.log (1+σ) / Real.log 2
  have he : 0 < ε := div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  have eq : 1+σ = (2:ℝ)^ε := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    unfold ε
    rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',Real.exp_log (by linarith)]
  obtain ⟨P,hP⟩ := approx ε he
  obtain ⟨a,_,bad⟩ := hit P
  obtain ⟨lo,hi⟩ := abs_lt.mp (hP a)
  unfold gridTensor at bad
  rw [eq,P.diag_eq,← Real.rpow_add (by norm_num : (0:ℝ)<2),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)] at bad
  rcases bad with bad|bad
  · exact not_lt_of_ge bad (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))
  · exact not_lt_of_ge bad (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))

theorem universalRate_of_approxGrids (points : ∃ᶠ m in atTop, ApproxGrid m) : UniversalRate :=
  universalRate_of_gridPoints (points.mono fun m p => (gridPoint_iff_approx m).mpr p)

/-- The distinguished full support is included even if a smaller witness
to infeasibility would have sufficed. -/
theorem gridPoint_obstruction (m : ℕ) :
    ¬ GridPoint m ↔ Separated (gridTensor m) (fun a => (2:ℝ)^gridQuote m a)
      {fullLabel (GridSite m)} :=
  (separation_iff (gridTensor m) (fun _ => diag_ne_zero _)
    (fun a => (2:ℝ)^gridQuote m a) (fun _ => Real.rpow_pos_of_pos (by norm_num) _)
    {fullLabel (GridSite m)} (singleton_nonempty _)).symm

#print axioms pair_reflects
#print axioms gridPoint_iff_price
#print axioms gridPoint_iff_approx
#print axioms universalRate_of_approxGrids
#print axioms gridPoint_obstruction
end ATG.Geo
