import LiftShared
import Mathlib.Data.Matrix.Rank

/-! Flatten one site against all remaining sites. A full shared label
then has a diagonal minor with one row per letter. All the other columns
are either zero or among those indexed by a constant letter. -/
noncomputable section
namespace ATG.Lift.Shared
open ATG.ModOrder ATG.Precision Matrix

variable {ι K : Type} {A B : ι → Type}

theorem subrank [Field K] {m n k l : Type} [Fintype m] [Fintype n] [Fintype l]
    (M : Matrix m n K) (f : k → m) (g : l → n) :
    (M.submatrix f g).rank ≤ M.rank := by
  classical
  have rows : (M.submatrix f id).rank ≤ M.rank := by
    have h := submatrix_mul (1 : Matrix m m K) M f id id Function.bijective_id
    rw [Matrix.one_mul, submatrix_id_id] at h
    rw [h]
    exact rank_mul_le_right _ _
  have h := submatrix_mul (M.submatrix f id) (1 : Matrix n n K) id id g Function.bijective_id
  rw [Matrix.mul_one, submatrix_id_id, submatrix_submatrix] at h
  change M.submatrix f g = _ at h
  rw [h]
  exact (rank_mul_le_left _ _).trans rows

abbrev Columns (i₀ : ι) (A : ι → Type) := (i : {j // j ≠ i₀}) → A i.val

variable [DecidableEq ι]

def combine (i₀ : ι) (u : A i₀) (v : Columns i₀ A) : Key A :=
  fun i => if h : i = i₀ then h.symm ▸ u else v ⟨i,h⟩

def matrix (i₀ : ι) (Z : Data K A) : Matrix (A i₀) (Columns i₀ A) K :=
  of fun u v => Z (combine i₀ u v)

variable [Fintype ι]

theorem matrix_select [Field K] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (i₀ : ι) (e : (i : ι) → A i → B i) (Y : Data K B) :
    (matrix i₀ (A := A) (fun u => Y (fun i => e i (u i)))).rank ≤ (matrix i₀ Y).rank := by
  let cols (v : Columns i₀ A) : Columns i₀ B := fun i => e i.val (v i)
  refine le_of_eq_of_le ?_ (subrank (matrix i₀ Y) (e i₀) cols)
  congr 1
  ext u v
  apply congrArg Y
  funext i
  by_cases h : i = i₀
  · subst i; simp [combine]
  · simp [combine,h,cols]

variable [Nontrivial ι] (K) [RCLike K] (i₀ : ι)

open scoped Classical in
theorem diagonal_rank {α : Type} [DecidableEq α] [Fintype α]
    (U : Based ι) (f : ∀ i, U.axis i ≃ α)
    (ent : ∀ z, U.entries z = if ∃ a, ∀ i, f i (z i) = a then 1 else 0) :
    (matrix i₀ (castData K U)).rank = Fintype.card α := by
  apply le_antisymm
  · exact (rank_le_card_height _).trans_eq (Fintype.card_congr (f i₀))
  obtain ⟨j,hj⟩ := exists_ne i₀
  let rows := (f i₀).symm
  let cols (v : α) : Columns i₀ U.axis := fun i => (f i.val).symm v
  have idt : (matrix i₀ (castData K U)).submatrix rows cols = (1 : Matrix α α K) := by
    ext u v
    let z := combine i₀ (rows u) (cols v)
    have uniform : (∃ a, ∀ i, f i (z i) = a) ↔ u = v := by
      constructor
      · rintro ⟨a,ha⟩
        simpa [z,combine,hj,rows,cols] using (ha i₀).trans (ha j).symm
      · rintro rfl
        refine ⟨u,fun i => ?_⟩
        by_cases h : i = i₀
        · subst i; simp [z,combine,rows]
        · simp [z,combine,h,cols]
    change (U.entries z : K) = _
    rw [ent, if_congr uniform rfl rfl, one_apply]
    split <;> simp
  have le := subrank (matrix i₀ (castData K U)) rows cols
  rwa [idt,rank_one] at le

theorem target_rank_over (t : Unit → ℕ) :
    (matrix i₀ (castData K (target (sites ι) t))).rank = 2 ^ t () := by
  rw [diagonal_rank K i₀ _ (targetEquiv t) (target_entry t), Fintype.card_fin]

theorem supply_rank_over (x : Unit → ℕ) (k : ℕ) :
    (matrix i₀ (castData K (supply (sites ι) x k))).rank = 2 ^ (k + x ()) := by
  rw [diagonal_rank K i₀ _ (supplyEquiv x k) (supply_entry x k),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add]

/-- A single flattening point suffices for a label on the whole site set. -/
def spectrumOver : Spectrum (sites ι) K where
  Point := Unit
  eval _ _ _ Z := (matrix i₀ Z).rank
  select _ _ _ _ _ e Y := Nat.cast_le.mpr (matrix_select i₀ e Y)
  value _ _ := 2
  on_bit _ i := by cases i; simp [target_rank_over]
  one_le _ _ := by norm_num
  nontrivial _ := ⟨(), by norm_num⟩
  on_sum _ x := by simp [supply_rank_over]

theorem sum_eval_over (x : Unit → ℕ) :
    (spectrumOver K i₀).eval () _ (castData K (supply (sites ι) x 0)) = (2 : ℝ) ^ x () := by
  simp [spectrumOver,supply_rank_over]

theorem read_rank_over (t : Unit → ℕ) (n : ℕ)
    (Z : Data K (Axis (target (sites ι) t).axis n)) :
    ((of (fun u v : Fin n → Fin (2^t ()) =>
      Z (fun i => if i = i₀ then read t n i u else read t n i v))).rank : ℝ) ≤
      (spectrumOver K i₀).eval () _ Z := by
  apply Nat.cast_le.mpr
  let cols (v : Fin n → Fin (2^t ())) : Columns i₀ (Axis (target (sites ι) t).axis n) :=
    fun i => read t n i.val v
  refine le_of_eq_of_le ?_ (subrank (matrix i₀ Z) (read t n i₀) cols)
  congr 1
  ext u v
  apply congrArg Z
  funext i
  by_cases h : i = i₀
  · subst i; simp [combine]
  · simp [combine,h,cols]

#print axioms subrank
#print axioms matrix_select
#print axioms diagonal_rank
#print axioms target_rank_over
#print axioms supply_rank_over
#print axioms spectrumOver
#print axioms sum_eval_over
#print axioms read_rank_over
end ATG.Lift.Shared
