import GeoRegionData

/-! Uniform subdivisions with dyadic lower heights. The interpolation
error separates the mesh size and the endpoint rounding precision. -/
noncomputable section
namespace ATG.Geo
open Real

def gridHeight (bits : ℕ) (r : ℝ) : ℝ :=
  (⌊(2:ℝ)^bits * √(8*r*(1-r))⌋₊ : ℝ) / 2^bits

theorem gridHeight_error (bits : ℕ) (r : ℝ) :
    0 ≤ √(8*r*(1-r)) - gridHeight bits r ∧
      √(8*r*(1-r)) - gridHeight bits r ≤ 1/2^bits := by
  let x := √(8*r*(1-r))
  have pos : 0 < (2:ℝ)^bits := by positivity
  unfold gridHeight
  constructor
  · rw [sub_nonneg, div_le_iff₀ pos, mul_comm]
    exact Nat.floor_le (by positivity)
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ pos, mul_comm, add_comm]
    exact (Nat.lt_floor_add_one ((2:ℝ)^bits * x)).le

private theorem gridHeight_sq (bits : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (gridHeight bits r)^2 ≤ 8*r*(1-r) := by
  have right := sub_nonneg.mpr hr'
  have low : 0 ≤ gridHeight bits r := by unfold gridHeight; positivity
  exact ((sq_le_sq₀ low (sqrt_nonneg _)).mpr
    (sub_nonneg.mp (gridHeight_error bits r).1)).trans_eq (sq_sqrt (by positivity))

def gridChord (n bits : ℕ) (i : Fin n) : RegionChord := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  let l := (i.val : ℝ) / n
  let h := ((i.val : ℝ) + 1) / n
  have low : 0 ≤ l := by unfold l; positivity
  have order : l ≤ h := div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) pos.le
  have high : h ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast i.isLt)
  exact ⟨l,h,gridHeight bits l,gridHeight bits h,low,order,high,
    by unfold gridHeight; positivity,by unfold gridHeight; positivity,
    gridHeight_sq bits low (order.trans high), gridHeight_sq bits (low.trans order) high⟩

/-- At the right boundary choose the final interval. -/
theorem grid_cover (n bits : ℕ) (hn : 0 < n) : CoversRatios (gridChord n bits) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  intro r hr hr'
  rcases hr'.eq_or_lt with eq|lt
  · subst r
    let i : Fin n := ⟨n-1,by omega⟩
    refine ⟨i,(gridChord n bits i).high.trans' (gridChord n bits i).order,?_⟩
    change 1 ≤ ((i.val : ℝ) + 1) / n
    rw [le_div_iff₀ pos,one_mul,← Nat.cast_add_one]
    exact Nat.cast_le.mpr (by change n ≤ n - 1 + 1; omega)
  have h : 0 ≤ r*n := mul_nonneg hr pos.le
  have idx := (Nat.floor_lt h).mpr (show r*(n:ℝ) < (n:ℝ) from mul_lt_of_lt_one_left pos lt)
  exact ⟨⟨_,idx⟩, (div_le_iff₀ pos).mpr (Nat.floor_le h),
    (le_div_iff₀ pos).mpr (Nat.lt_floor_add_one _).le⟩

theorem grid_gap (n bits : ℕ) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let s := gridChord n bits i
    let r := (1-t)*s.l + t*s.h
    √(8*r*(1-r)) - ((1-t)*s.L+t*s.H) ≤ √(2/(n:ℝ)) + 1/2^bits := by
  let s := gridChord n bits i
  have len : 2*(s.h-s.l) = 2/(n:ℝ) := by
    change 2*(((i.val:ℝ)+1)/n - (i.val:ℝ)/n) = _
    ring
  rw [← len]
  exact region_rounded_gap s.low s.order s.high (gridHeight_error bits s.l).2
    (gridHeight_error bits s.h).2 ht ht' rfl

#print axioms gridHeight_error
#print axioms grid_cover
#print axioms grid_gap
end ATG.Geo
