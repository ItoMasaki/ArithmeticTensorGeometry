import MixedTriangle
import MixedGrowth

/-! The fixed copy exponent 3 and accuracy multiplier 19 work for
every subsequent height constant. This order of quantifiers refutes
the modular relation on the actual tensors of the triangle example. -/
namespace ATG.Geo.TriangleGap
open ATG.ModOrder ATG.Precision ATG.Slices Finset Filter

theorem test_fails (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ¬ Test (target edges (fun _ => 3)).entries
      (supply edges (fun _ => 6) 0).entries 3 19 K n := by
  filter_upwards [triangle_growth (2*K+22),eventually_gt_atTop 0] with n gap hn
  rintro ⟨J,inst,f,copies,bound,acc⟩
  have cost := triangle_mixed_cost f bound acc (by omega)
  have factor : 2*(K*n + 8*n) + 6*n + 1 = (2*K+22)*n+1 := by ring
  rw [factor] at cost
  exact (not_le_of_gt (gap (Fintype.card J) copies)) cost

/-- Three demand bits on each edge cannot be obtained from the direct
sum of the six-bit edges with selector zero, even with both errors. -/
theorem obstruction :
    ¬ (target edges (fun _ => 3) ≤ supply edges (fun _ => 6) 0) := by
  intro comp
  change Rel _ _ at comp
  obtain ⟨K,success⟩ := comp.2.2 3 (by decide) 19 (by decide)
  obtain ⟨n,ok,bad⟩ := (success.and (test_fails K)).exists
  exact bad ok

/-- Passing the numerical inequality for every line is insufficient
for the modular comparison. Both statements use the same edge family. -/
theorem lines_insufficient :
    (∀ z : Fin 3 → ℝ, ∑ i, 3 * width (line z).w (edges i) ≤
      (line z).quoteSupply edges (fun _ => 6) 0) ∧
      ¬ (target edges (fun _ => 3) ≤ supply edges (fun _ => 6) 0) :=
  ⟨all_lines,obstruction⟩

#print axioms test_fails
#print axioms obstruction
#print axioms lines_insufficient
end ATG.Geo.TriangleGap
