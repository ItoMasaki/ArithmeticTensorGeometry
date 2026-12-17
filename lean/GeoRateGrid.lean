import GeoRateLimit

/-! One sequence of finite grids eventually contains an isometric copy
of each finite integer placement. Translate the coordinates into the box
and fill any remaining dimensions with zero. -/
noncomputable section
namespace ATG.Geo
open Filter Finset

abbrev GridSite (m : ℕ) := Fin (m+1) → Fin (m+2)

def gridPlacement (m : ℕ) : GridSite m → EuclideanSpace ℝ (Fin (m+1)) :=
  fun x => (EuclideanSpace.equiv _ ℝ).symm fun i => ((x i).val : ℝ)

theorem grid_injective (m : ℕ) : Function.Injective (gridPlacement m) := by
  intro x y h
  funext j
  apply Fin.ext
  exact Nat.cast_injective (R := ℝ)
    (congrArg (fun p : EuclideanSpace ℝ (Fin (m+1)) => p j) h)

variable {ι : Type} {d : ℕ}

theorem grid_embedding (z : ι → Fin d → ℤ) (hz : Function.Injective (integerPlacement z))
    {m : ℕ} (hd : d ≤ m+1) (box : ∀ i j, 2 * (z i j).natAbs ≤ m) :
    ∃ e : ι ↪ GridSite m, ∀ i j, dist (integerPlacement z i) (integerPlacement z j) =
      dist (gridPlacement m (e i)) (gridPlacement m (e j)) := by
  let f := Fin.castLEEmb hd
  let y (i : ι) (j : Fin d) : Fin (m+2) :=
    ⟨(z i j + ↑(m/2)).toNat,by have := box i j; omega⟩
  have coord (i : ι) (j : Fin d) : ((y i j).val : ℝ) = (z i j : ℝ) + ↑(m/2 : ℕ) := by
    have eq : ((y i j).val : ℤ) = z i j + ↑(m/2 : ℕ) :=
      Int.toNat_of_nonneg (by have := box i j; omega)
    simpa only [Int.cast_natCast,Int.cast_add] using (congrArg (fun n : ℤ => (n:ℝ)) eq)
  let e (i : ι) : GridSite m := Function.extend f (y i) (fun _ => 0)
  have pairs (i k : ι) : dist (integerPlacement z i) (integerPlacement z k) =
      dist (gridPlacement m (e i)) (gridPlacement m (e k)) := by
    rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq]
    congr 1
    change (∑ j, dist (z i j : ℝ) (z k j : ℝ) ^ 2) =
      ∑ j, dist ((e i j).val : ℝ) ((e k j).val : ℝ) ^ 2
    rw [← sum_subset (subset_univ (univ.map f)) (f := fun j =>
      dist ((e i j).val : ℝ) ((e k j).val : ℝ) ^ 2) ?_,sum_map]
    · refine sum_congr rfl fun j _ => ?_
      simp only [e,f.injective.extend_apply,coord,dist_add_right]
    intro j _ out
    have miss : ¬ ∃ a, f a = j := by simpa using out
    simp [e,Function.extend_apply' _ _ _ miss]
  have inj : Function.Injective e := by
    intro i k eq
    apply hz
    rw [← dist_eq_zero,pairs,eq,dist_self]
  exact ⟨⟨e,inj⟩,pairs⟩

theorem eventually_grid_embedding [Fintype ι] (z : ι → Fin d → ℤ)
    (hz : Function.Injective (integerPlacement z)) :
    ∀ᶠ m : ℕ in atTop, ∃ e : ι ↪ GridSite m, ∀ i j,
      dist (integerPlacement z i) (integerPlacement z j) =
        dist (gridPlacement m (e i)) (gridPlacement m (e j)) := by
  have box : ∀ᶠ m : ℕ in atTop, ∀ i j, 2 * (z i j).natAbs ≤ m :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop d,box] with m hd h
  exact grid_embedding z hz (by omega) h

#print axioms grid_injective
#print axioms grid_embedding
#print axioms eventually_grid_embedding
end ATG.Geo
