import LiftCore

/-! Reindexing a word of length n*b as b words of length n preserves all
tensor entries. The same local permutation on both sides of a restriction
preserves its copy count and coefficient bound. -/
noncomputable section
namespace ATG.Lift
open ATG.ModOrder ATG.Precision Finset

variable {ι : Type} {A B : ι → Type}

def chunk (A : ι → Type) (n b : ℕ) (x : Key (Axis A (n*b))) :
    Key (Axis (Axis A n) b) := fun i j k => x i (finProdFinEquiv (k,j))

def chunkEquiv (A : ι → Type) (n b : ℕ) :
    Key (Axis A (n*b)) ≃ Key (Axis (Axis A n) b) where
  toFun := chunk A n b
  invFun x i p := x i (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1
  left_inv x := by
    funext i p
    exact congrArg (x i) (finProdFinEquiv.apply_symm_apply p)
  right_inv x := by funext i j k; simp [chunk]

theorem power_chunk (X : Tensor A) (n b : ℕ) (x : Key (Axis A (n*b))) :
    power (power X n) b (chunk A n b x) = power X (n*b) x := by
  unfold power
  calc
    _ = ∏ p : Fin n × Fin b, X (fun i => x i (finProdFinEquiv p)) := by
      rw [Fintype.prod_prod_type, Finset.prod_comm]
      rfl
    _ = _ := Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl

theorem power_unit {Y : Tensor B} (hy : ∃ y, Y y = 1) (n : ℕ) :
    ∃ y, power Y n y = 1 := by
  obtain ⟨y,hy⟩ := hy
  exact ⟨fun i _ => y i, prod_eq_one fun _ _ => hy⟩

variable {K : Type} [NormedField K] [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (B i)] {n b m h : ℕ}

theorem Rep.flatten {Y : Tensor B} {U : Data K (Axis (Axis A n) b)}
    (p : Rep (power (power Y n) b) U m h) :
    Rep (power Y (n*b)) (fun x => U (chunk A n b x)) m h := by
  obtain ⟨J, _, f, count, bound, eq⟩ := p
  let g : Local K (Axis A (n*b)) (Axis B (n*b)) J := fun i j x y =>
    f i j (fun l k => x (finProdFinEquiv (k,l))) (fun l k => y (finProdFinEquiv (k,l)))
  refine ⟨J, inferInstance, g, count, fun i j x y => bound i j _ _, ?_⟩
  funext x
  rw [← eq]
  unfold runK
  refine sum_congr rfl fun j _ => ?_
  apply Fintype.sum_equiv (chunkEquiv B n b)
  intro y
  rw [← power_chunk Y n b y]
  rfl

#print axioms power_chunk
#print axioms power_unit
#print axioms Rep.flatten
end ATG.Lift
