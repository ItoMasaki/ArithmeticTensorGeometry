import LiftIntegral
import LiftOrdinary
import CompareMatrixPower

/-! For two sites a single local map at each end realizes every
rank comparison. This includes rectangular and zero-dimensional formats. -/
noncomputable section
namespace ATG.Lift.Shared
open ATG.ModOrder ATG.Precision Matrix Finset

variable {A B : Bool → Type} {K : Type} [RCLike K]

private def asColumn (v : A false) : Columns true A
  | ⟨false,_⟩ => v
  | ⟨true,h⟩ => False.elim (h rfl)

private theorem column_eta (v : Columns true A) : asColumn (v ⟨false,by decide⟩) = v := by
  funext i
  rcases i with ⟨_|_,h⟩
  · rfl
  · exact (h rfl).elim

private def matrixKeys (A : Bool → Type) : Columns true A × A true ≃ Key A where
  toFun z := combine true z.2 z.1
  invFun y := (fun i => y i.val, y true)
  left_inv z := by
    apply Prod.ext
    · funext i
      simp [combine,i.property]
    · simp [combine]
  right_inv y := by
    funext i
    cases i <;> simp [combine]

omit [RCLike K] in
private theorem matrix_injective : Function.Injective (matrix true (A := A) (K := K)) := by
  intro Z Z' eq
  funext u
  obtain ⟨⟨v,w⟩,rfl⟩ := (matrixKeys A).surjective u
  exact congrFun (congrFun eq w) v

variable [∀ i, Fintype (B i)]

/-- The false-site map supplies the right matrix, with input and output
indices interchanged. No conjugation is used for complex coefficients. -/
theorem matrix_run (Y : Tensor B) (f : Local K A B Unit) :
    matrix true (runK f Y) =
      of (f true ()) * matrix true (fun y => (Y y : K)) *
        of (fun v w => f false () (w ⟨false,by decide⟩) (v ⟨false,by decide⟩)) := by
  ext u v
  simp only [matrix,of_apply,runK,Fintype.sum_unique,Fintype.prod_bool,Matrix.mul_apply,sum_mul]
  rw [← (matrixKeys B).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
  change f true () u z * f false () (v ⟨false,by decide⟩) (w ⟨false,by decide⟩) *
      (Y (combine true z w) : K) = _
  ring

variable [∀ i, Fintype (A i)]

theorem restrict_one_iff (Y : Tensor B) (Z : Data K A) :
    (∃ f : Local K A B Unit, runK f Y = Z) ↔
      (matrix true Z).rank ≤ (matrix true (fun y => (Y y : K))).rank := by
  constructor
  · rintro ⟨f,rfl⟩
    rw [matrix_run]
    exact ATG.MatrixSpectrum.rank_local _ _ _
  intro h
  obtain ⟨L,R,eq⟩ := (ATG.MatrixSpectrum.restrict_iff _ _).mpr h
  let f : Local K A B Unit := fun i _ => match i with
    | true => fun x y => L x y
    | false => fun x y => R (asColumn y) (asColumn x)
  refine ⟨f,matrix_injective ?_⟩
  rw [matrix_run]
  simpa only [f,column_eta] using eq

#print axioms matrix_run
#print axioms restrict_one_iff


omit [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
theorem cast_power (Y : Tensor B) (a : ℕ) :
    (fun y => (power Y a y : K)) = powK (fun y => (Y y : K)) a := by
  funext y
  simp [power,powK]

/-- The rank comparison needs one copy for every tensor power,
including exponent zero. -/
theorem one_copy_all_powers (Y : Tensor B) (Z : Data K A)
    (h : (matrix true Z).rank ≤ (matrix true (fun y => (Y y : K))).rank) (a : ℕ) :
    ∃ f : Local K (Axis A a) (Axis B a) Unit, runK f (power Y a) = powK Z a := by
  apply (restrict_one_iff _ _).mpr
  rw [cast_power,matrix_power,matrix_power]
  exact Nat.pow_le_pow_left h a

theorem copies_of_rank (X : Tensor B) {n : ℕ} (Z : Data K (Axis A n))
    (h : (matrix true Z).rank ≤ (matrix true (fun y => (X y : K))).rank ^ n) :
    ConstantCopies (power X n) Z := by
  refine ⟨1,fun a _ => ?_⟩
  have hp : (matrix true Z).rank ≤ (matrix true (fun y => (power X n y : K))).rank := by
    rwa [cast_power,matrix_power]
  obtain ⟨f,hf⟩ := one_copy_all_powers (power X n) Z hp a
  exact ⟨Unit,inferInstance,f,by simp,hf⟩

theorem fixedComparison (K : Type) [RCLike K] (A : Bool → Type)
    [∀ i, Fintype (A i)] (X : Tensor B) :
    FixedComparison (spectrumOver K true).eval A X := by
  intro n Z _ h
  apply copies_of_rank X Z
  have test : ((matrix true Z).rank : ℝ) <
      ((matrix true (fun y => (X y : K))).rank : ℝ) ^ n := h ()
  exact_mod_cast test.le

theorem spectralComparison (K : Type) [RCLike K] :
    SpectralComparison (spectrumOver K true) := by
  intro t x
  exact fixedComparison K (target (sites Bool) t).axis (supply (sites Bool) x 0).entries

#print axioms one_copy_all_powers
#print axioms copies_of_rank
#print axioms fixedComparison
#print axioms spectralComparison
end ATG.Lift.Shared
