import GeoTriangleGap

/-! The one-site factor of a slice sums over the readings of that
site. Each incident edge contributes its alphabet and every other
branch contributes a single reading. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Geo.TriangleGap ATG.Precision Finset

theorem supply_axis_card {ι I : Type} [DecidableEq ι] [Fintype I]
    (S : I → Finset ι) (x : I → ℕ) (k n : ℕ) (i : ι) :
    Fintype.card (Axis (supply S x k).axis n i) =
      (2^k * ∑ p, if i ∈ S p then 2^(x p) else 1)^n := by
  classical
  simp only [Axis,Fintype.card_fun,Fintype.card_fin]
  refine congrArg (· ^ n) ?_
  change Fintype.card (SupplyAxis S x k i) = _
  simp only [SupplyAxis,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  refine congrArg (2^k * ·) (sum_congr rfl fun p _ => ?_)
  by_cases hi : i ∈ S p
  · rw [if_pos hi]
    let e : (i ∈ S p → Fin (2^x p)) ≃ Fin (2^x p) :=
      ⟨fun f => f hi,fun a _ => a,fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)
  · rw [if_neg hi]
    exact Fintype.card_eq_one_iff.mpr
      ⟨fun u => False.elim (hi u),fun f => funext fun u => False.elim (hi u)⟩

theorem triangle_axis_card (n : ℕ) (i : Fin 3) :
    Fintype.card (Axis (supply edges (fun _ => 6) 0).axis n i) = 129 ^ n := by
  rw [supply_axis_card]
  refine congrArg (· ^ n) ?_
  fin_cases i <;> decide

theorem triangle_axis_size (n : ℕ) (i : Fin 3) :
    Fintype.card (Axis (supply edges (fun _ => 6) 0).axis n i) ≤ 2^(8*n) := by
  rw [triangle_axis_card,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

#print axioms supply_axis_card
#print axioms triangle_axis_card
#print axioms triangle_axis_size
end ATG.Slices
