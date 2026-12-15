import SliceExact
import GeoTriangleGap

/-! The three-site inequality and its sharp value on the demand from
the equilateral triangle example. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Precision ATG.Geo ATG.Geo.TriangleGap Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]
  {J : Fin 3 → Type} [∀ i, Fintype (J i)]

/-- The three families of slices need not use the same direction.
Each denominator counts just the shared labels incident to that site. -/
theorem three_site_lower (S : I → Finset (Fin 3)) (d : I → ℕ) (hd : ∀ p, 0 < d p)
    (h : HasSlices (fun x => ((labels S d).entries x : ℝ)) J) :
    1 ≤ (Fintype.card (J 0) : ℝ) / siteDim S d 0 +
        (Fintype.card (J 1) : ℝ) / siteDim S d 1 +
        (Fintype.card (J 2) : ℝ) / siteDim S d 2 := by
  have lifted : HasSlices (fun x => (power (labels S d).entries 1 x : ℝ)) J := by
    simpa only [power,Fin.prod_univ_one] using
      h.select (fun i (v : Axis (labels S d).axis 1 i) => v 0)
  simpa only [Fin.sum_univ_three,pow_one] using labels_lower_real S d hd 1 lifted

/-- The denominator of the power bound can also be read from cut capacities. -/
theorem three_target_lower (S : I → Finset (Fin 3)) (t : I → ℕ) (n : ℕ)
    (h : HasSlices (power (target S t).entries n) J) :
    1 ≤ ∑ i, (Fintype.card (J i) : ℝ) / (capacity {i} (target S t) ^ n : ℕ) := by
  simp_rw [← siteDim_target]
  exact labels_lower S (fun p => 2 ^ t p) (fun _ => by positivity) n h

theorem triangle_incident (i j : Fin 3) : Cross {i} (edges j) ↔ i ∈ edges j := by
  unfold Cross
  revert i j
  decide

theorem triangle_dim (i : Fin 3) : siteDim edges (fun _ => 2 ^ 3) i = 64 := by
  have entries (j : Fin 3) : (if Cross {i} (edges j) then 2 ^ 3 else 1 : ℕ) =
      if i ∈ edges j then 8 else 1 := by
    by_cases h : i ∈ edges j <;> simp [triangle_incident,h]
  unfold siteDim
  simp_rw [entries]
  fin_cases i <;> decide

theorem triangle_rank (n : ℕ) :
    IsLeast (counts (power (target edges (fun _ => 3)).entries n)) (64 ^ n) := by
  simpa only [← siteDim_target, triangle_dim, inf'_const] using
    target_rank edges n (fun _ => 3)

theorem triangle_rank_real (n : ℕ) :
    IsLeast (counts (fun x => (power (target edges (fun _ => 3)).entries n x : ℝ)))
      (64 ^ n) := by
  have eq : (univ.inf' univ_nonempty fun i => siteDim edges (fun _ => 2 ^ 3) i ^ n) =
      64 ^ n := by simp only [triangle_dim,inf'_const]
  rw [← eq]
  exact labels_rank_real edges (fun _ => 2 ^ 3) (fun _ => by norm_num) n

#print axioms three_site_lower
#print axioms three_target_lower
#print axioms triangle_dim
#print axioms triangle_rank
#print axioms triangle_rank_real
end ATG.Slices
