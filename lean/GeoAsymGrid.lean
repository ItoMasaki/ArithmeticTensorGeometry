import GeoAsymData

/-! A rational mesh on the twelve boundary faces of the triangular
frame cube. Rounding a frame to the nearest mesh point preserves every
active face, so in particular the width stays bounded away from zero. -/
noncomputable section
namespace ATG.Geo
open Finset

def frameGrid (n : ℕ) : Finset (Fin 6 → ℝ) := by
  classical
  exact (univ.image (fun c : Fin 6 → Fin (2*n+1) =>
    fun i => ((c i).val : ℝ) / n - 1)).filter FrameValid

theorem frame_grid_valid {n : ℕ} {x : Fin 6 → ℝ} (hx : x ∈ frameGrid n) : FrameValid x := by
  classical
  exact (mem_filter.mp hx).2

private theorem round_frame_coord (n : ℕ) (hn : 0 < n) (z : ℝ) (hz : |z| ≤ 1) :
    ∃ j : Fin (2*n+1), let r := (j.val : ℝ) / n - 1;
                        |r| ≤ 1 ∧ |z - r| ≤ 1 / (2 * (n:ℝ)) ∧ (|z| = 1 → |r| = 1) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨lo,hi⟩ := abs_le.mp hz
  let t := (z + 1) * (n:ℝ) + 1/2
  have bounds : 0 ≤ t ∧ t < ((2*n+1:ℕ):ℝ) := by
    unfold t
    push_cast
    constructor <;> nlinarith
  have below := Nat.floor_le bounds.1
  have above := Nat.lt_floor_add_one t
  let j : Fin (2*n+1) := ⟨⌊t⌋₊,(Nat.floor_lt bounds.1).mpr bounds.2⟩
  have hj : j.val ≤ 2*n := Nat.le_of_lt_succ j.isLt
  have jle : (j.val:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hj
  refine ⟨j,?_⟩
  dsimp only
  have valid : |(j.val:ℝ) / n - 1| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith only [div_nonneg (Nat.cast_nonneg j.val) pos.le]
    · linarith only [(div_le_iff₀ pos).mpr jle]
  refine ⟨valid,?_,?_⟩
  · change (j.val:ℝ) ≤ t at below
    change t < (j.val:ℝ) + 1 at above
    unfold t at below above
    have p : 0 < 2*(n:ℝ) := by positivity
    rw [le_div_iff₀ p,← abs_of_pos p,← abs_mul,abs_le]
    rw [mul_comm (2:ℝ),← mul_assoc,sub_mul,sub_mul _ _ (n:ℝ),div_mul_cancel₀ _ pos.ne']
    constructor <;> linarith only [below,above]
  · intro eq
    apply (abs_eq zero_le_one).mpr
    rcases (abs_eq zero_le_one).mp eq with eq|eq
    · have lb : 2*n ≤ j.val := by
        apply Nat.le_of_lt_succ
        rw [← Nat.cast_lt (α := ℝ)]
        push_cast
        change t < (j.val:ℝ) + 1 at above
        unfold t at above
        rw [eq] at above
        linarith
      left
      rw [le_antisymm hj lb]
      push_cast
      field_simp
      ring
    · have hzero : j.val < 1 := by
        rw [← Nat.cast_lt (α := ℝ)]
        change (j.val:ℝ) ≤ t at below
        unfold t at below
        rw [eq] at below
        push_cast
        linarith
      right
      simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hzero)]

theorem frame_grid_nearest (n : ℕ) (hn : 0 < n) {x : Fin 6 → ℝ} (hx : FrameValid x) :
    ∃ y ∈ frameGrid n, ∀ i, |x i - y i| ≤ 1 / (2 * (n:ℝ)) := by
  classical
  choose c hc using fun i => round_frame_coord n hn (x i) (hx.1 i)
  obtain ⟨j,hj⟩ := hx.2
  refine ⟨fun i => ((c i).val : ℝ) / n - 1, ?_, fun i => (hc i).2.1⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨c,mem_univ _,rfl⟩,
    fun i => (hc i).1,j,(hc j).2.2 hj⟩

theorem frame_grid_cover (n : ℕ) (hn : 0 < n) {x : Fin 6 → ℝ} (hx : FrameValid x) :
    ∃ y ∈ frameGrid n, ∀ i, |x i - y i| ≤ 1 / (n:ℝ) := by
  obtain ⟨y,hy,h⟩ := frame_grid_nearest n hn hx
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨y,hy,fun i => (h i).trans (one_div_le_one_div_of_le pos (by linarith))⟩

theorem frame_grid_card_le (n : ℕ) : (frameGrid n).card ≤ 12 * (2*n+1)^5 := by
  classical
  let face : Fin 6 × Bool × (Fin 5 → Fin (2*n+1)) → Fin 6 → ℝ :=
    fun f => f.1.insertNth (α := fun _ => ℝ) (if f.2.1 then 1 else -1)
      (fun j => ((f.2.2 j).val:ℝ) / n - 1)
  have sub : frameGrid n ⊆ univ.image face := by
    intro x hx
    obtain ⟨h,_,i,hi⟩ := mem_filter.mp hx
    obtain ⟨c,_,hc⟩ := mem_image.mp h
    obtain ⟨sign,hs⟩ : ∃ b : Bool, (if b then (1:ℝ) else -1) = x i := by
      rcases (abs_eq zero_le_one).mp hi with hpos|hneg
      · exact ⟨true,hpos.symm⟩
      · exact ⟨false,hneg.symm⟩
    refine mem_image.mpr ⟨(i,sign,fun j => c (i.succAbove j)),mem_univ _,?_⟩
    funext k
    refine Fin.succAboveCases i ?_ (fun j => ?_) k
    · simpa only [face,Fin.insertNth_apply_same] using hs
    · simpa only [face,Fin.insertNth_apply_succAbove] using congrFun hc (i.succAbove j)
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin]
  norm_num [← mul_assoc]

#print axioms frame_grid_valid
#print axioms frame_grid_nearest
#print axioms frame_grid_cover
#print axioms frame_grid_card_le
end ATG.Geo
