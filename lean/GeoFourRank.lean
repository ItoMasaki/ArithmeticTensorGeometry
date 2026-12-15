import MixedContract
import SmallBound
import Mathlib.Data.Matrix.Rank

/-! An integral matrix obtained by product tests may have entries and
low errors larger than those of the original tensor. Ternary annihilators
of the approximating rows still lie in the exact left kernel. -/
namespace ATG.Geo
open ATG.ModOrder ATG.Slices Finset Module Matrix

variable {U V R : Type} [Fintype U] {h b q : ℕ}

private theorem integral_column (size : Fintype.card U ≤ 2^b) (tiny : b+b < q)
    (x y : U → ℚ) (hx : ∀ i, Height b (x i)) (integ : ∀ i, ∃ z : ℤ, x i = z)
    (acc : ∀ i, ∃ g l : ℚ, High q g ∧ |l| ≤ (↑(2^b : ℕ) : ℚ) / 2^q ∧
      x i = y i + g + l)
    (v : U → ℤ) (hv : Ternary v) (zero : ∑ i, (v i : ℚ) * y i = 0) :
    ∑ i, (v i : ℚ) * x i = 0 := by
  choose z hz using integ
  choose g l high low split using acc
  let k := ∑ i, v i * z i
  have value : ∑ i, (v i : ℚ) * x i = (k : ℚ) := by simp only [k,hz,Int.cast_sum,Int.cast_mul]
  have bd : |k| ≤ (↑(2^(b+b) : ℕ) : ℤ) := by
    have ht : Height (b+b) (∑ i, (v i : ℚ) * x i) :=
      Height.sum size fun i => by simpa only [zero_add] using (hv.height i).mul (hx i)
    have le := ht.1
    rw [value] at le
    exact_mod_cast le
  have small : |∑ i, (v i : ℚ) * l i| ≤ (↑(2^(b+b) : ℕ) : ℚ) / 2^q := by
    calc
      _ ≤ ∑ i, |(v i : ℚ) * l i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : U, (↑(2^b : ℕ) : ℚ) / 2^q := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast hv i)).trans (low i)
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,pow_add, Nat.cast_mul]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr size) (by positivity)) (by positivity)
  have big : High q (∑ i, (v i : ℚ) * g i) :=
    High.sum fun i => High.scale (a := 0) (by simpa using high i) (hv.height i)
  have eq : (k : ℚ) = (∑ i, (v i : ℚ) * g i) + ∑ i, (v i : ℚ) * l i := by
    rw [← value]
    simp only [split,mul_add,sum_add_distrib,zero,zero_add]
  rw [value,integer_gap (Nat.pow_lt_pow_right (by decide : 1 < 2) tiny) big small k eq bd,
    Int.cast_zero]

variable [Fintype V] [Fintype R] {M N : Matrix U V ℚ}

/-- With at most 2^b tested rows, precision above 2b suffices to convert
a mixed-error factorization into a linear bound on exact real rank. -/
theorem four_matrix_rank (size : Fintype.card U ≤ 2^b) (tiny : b+b < q)
    (hx : ∀ i j, Height b (M i j)) (integ : ∀ i j, ∃ z : ℤ, M i j = z)
    (acc : ∀ i j, ∃ g l : ℚ, High q g ∧ |l| ≤ (↑(2^b : ℕ) : ℚ) / 2^q ∧
      M i j = N i j + g + l)
    (f : R → U → ℚ) (g : R → V → ℚ) (hf : ∀ r i, Height h (f r i))
    (eq : ∀ i j, N i j = ∑ r, f r i * g r j) :
    (M.map (Rat.cast : ℚ → ℝ)).rank ≤ Fintype.card R * (2*h+b+1) := by
  let A := M.map (Rat.cast : ℚ → ℝ)
  have ker : smallSpan f ≤ LinearMap.ker Aᵀ.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,ann,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    have zero : ∑ i, (v i : ℚ) * N i j = 0 := by
      simp only [eq,mul_sum,← mul_assoc]
      rw [sum_comm]
      exact sum_eq_zero fun r _ => by rw [← sum_mul,ann r,zero_mul]
    have exactCol := integral_column size tiny (fun i => M i j) (fun i => N i j)
      (fun i => hx i j) (fun i => integ i j) (fun i => acc i j) v hv zero
    simpa only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,A,map_apply,Pi.zero_apply,
      Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,Rat.cast_zero,mul_comm] using
        congrArg (fun a : ℚ => (a : ℝ)) exactCol
  have rank : A.rank ≤ smallCodim f := by
    have dim := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi,← smallCodim_add f,← Matrix.rank,rank_transpose] at dim
    have le := Submodule.finrank_mono ker
    omega
  have bits := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp size
  exact (rank.trans (smallCodim_le_bits f h hf)).trans
    (Nat.mul_le_mul_left _ (by omega))

/-- Product tests of height zero preserve the high multiple exactly.
The key count bounds both the integral output and the accumulated low error. -/
theorem four_contract_rank {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ι → Type} [∀ i, Fintype (A i)] {X Y : Tensor A}
    (hx : ∀ x, Height 0 (X x)) (size : Fintype.card (Key A) ≤ 2^b)
    (rows : Fintype.card U ≤ 2^b) (acc : Accuracy q X Y) (tiny : b+b < q)
    (w : U → V → ∀ i, A i → ℤ) (small : ∀ a c i, Ternary (w a c i))
    (f : R → U → ℚ) (g : R → V → ℚ) (hf : ∀ r i, Height h (f r i))
    (eq : ∀ i j, intContract Y (w i j) = ∑ r, f r i * g r j) :
    ((Matrix.of fun i j => intContract X (w i j)).map (Rat.cast : ℚ → ℝ)).rank ≤
      Fintype.card R * (2*h+b+1) := by
  refine four_matrix_rank (N := Matrix.of fun i j => intContract Y (w i j))
    rows tiny ?_ ?_ ?_ f g hf eq
  · intro i j
    obtain ⟨z,hz,bd⟩ := intContract_bound hx (small i j)
    rw [Matrix.of_apply,hz]
    exact ⟨by exact_mod_cast bd.trans (Int.ofNat_le.mpr size),z * 2^b,by simp⟩
  · intro i j
    obtain ⟨z,hz,_⟩ := intContract_bound hx (small i j)
    exact ⟨z,hz⟩
  · intro i j
    obtain ⟨u,v,hu,hv,split⟩ := contract_errors acc (w i j) (small i j)
    exact ⟨u,v,hu,hv.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr size) (by positivity)),split⟩

#print axioms four_matrix_rank
#print axioms four_contract_rank
end ATG.Geo
