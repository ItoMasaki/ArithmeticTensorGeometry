import ModularRank
import MatrixSpectrum

/-! A nontrivial cut sees both copies of a direct sum's branch tag.
Keeping just keys with a constant tag retains every nonzero row and
column. The remaining matrix is block diagonal, even for empty axes. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Matrix

variable {J : Type} [Fintype J]

private theorem block_rank_le [DecidableEq J] {A B : J → Type}
    [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (M : ∀ j, Matrix (A j) (A j) ℚ) (N : ∀ j, Matrix (B j) (B j) ℚ)
    (h : ∀ j, MatrixSpectrum.Restricts (M j) (N j)) :
    (blockDiagonal' N).rank ≤ (blockDiagonal' M).rank := by
  unfold MatrixSpectrum.Restricts at h
  choose L R h using h
  apply MatrixSpectrum.Restricts.monotone (M := blockDiagonal' M)
  exact ⟨blockDiagonal' L, blockDiagonal' R, by
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext h)⟩

private theorem block_rank [DecidableEq J] {A : J → Type} [∀ j, Fintype (A j)]
    (M : ∀ j, Matrix (A j) (A j) ℚ) :
    (blockDiagonal' M).rank = ∑ j, (M j).rank := by
  let D := (1 : ∀ j, Matrix (Fin (M j).rank) (Fin (M j).rank) ℚ)
  have eq := le_antisymm (block_rank_le D M fun j => (MatrixSpectrum.normal (M j)).2)
    (block_rank_le M D fun j => (MatrixSpectrum.normal (M j)).1)
  simpa only [D,blockDiagonal'_one,rank_one,Fintype.card_sigma,Fintype.card_fin] using eq

private theorem span_select {α β γ : Type} (v : α → β → ℚ) (e : γ → α)
    (h : ∀ i j, v i j ≠ 0 → ∃ k, v (e k) = v i) :
    Submodule.span ℚ (Set.range v) = Submodule.span ℚ (Set.range (v ∘ e)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (Set.range_comp_subset_range _ _))
  rintro _ ⟨i,rfl⟩
  by_cases zero : v i = 0
  · rw [zero]
    exact Submodule.zero_mem _
  obtain ⟨j,hj⟩ := Function.ne_iff.mp zero
  exact Submodule.subset_span (h i j hj)

variable {ι : Type} [Nonempty ι] (X : J → Based ι)

private def tagged (u : Σ j, Key (X j).axis) : Key (pointSum X).axis :=
  fun i => ⟨u.1, u.2 i⟩

private theorem tagged_inj : Function.Injective (tagged X) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ eq
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : j = k := congrArg Sigma.fst (congrFun eq i)
  subst k
  exact congrArg (Sigma.mk j) (funext fun a =>
    eq_of_heq (Sigma.mk.inj (congrFun eq a)).2)

private theorem tagged_entry (u : Σ j, Key (X j).axis) :
    (pointSum X).entries (tagged X u) = (X u.1).entries u.2 := by
  unfold pointSum
  dsimp only
  split
  · rename_i h
    rw [tagged_inj X (show tagged X h.choose = tagged X u from (funext h.choose_spec).symm)]
  · rename_i h
    exact (h ⟨u,fun _ => rfl⟩).elim

private theorem tagged_of_ne {z : Key (pointSum X).axis}
    (h : (pointSum X).entries z ≠ 0) : ∃ u, z = tagged X u := by
  unfold pointSum at h
  dsimp only at h
  split at h
  · rename_i ok
    exact ⟨ok.choose, funext ok.choose_spec⟩
  · exact (h rfl).elim

variable [DecidableEq ι] [Fintype ι]

theorem cutRank_sum (L : Finset ι) (hl : L.Nonempty) (hr : ∃ i, i ∉ L)
    (X : J → Based ι) : cutRank L (pointSum X) = ∑ j, cutRank L (X j) := by
  classical
  let M := Matrix.of fun x y : Key (pointSum X).axis => (pointSum X).entries (mix L x y)
  let N := fun j => Matrix.of fun x y : Key (X j).axis => (X j).entries (mix L x y)
  let e := tagged X
  have rows : M.rank = (M.submatrix e id).rank := by
    rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
    refine congrArg (fun s : Submodule ℚ _ => Module.finrank ℚ s) (span_select M.row e ?_)
    intro x y h
    obtain ⟨u,hu⟩ := tagged_of_ne X (z := mix L x y) h
    refine ⟨u,funext fun w => ?_⟩
    change (pointSum X).entries (mix L (tagged X u) w) = (pointSum X).entries (mix L x w)
    rw [← hu]
    congr 1
    funext i
    by_cases hi : i ∈ L <;> simp [mix,hi]
  have cols : (M.submatrix e id).rank = (M.submatrix e e).rank := by
    rw [rank_eq_finrank_span_cols,rank_eq_finrank_span_cols]
    refine congrArg (fun s : Submodule ℚ _ => Module.finrank ℚ s)
      (span_select (M.submatrix e id).col e ?_)
    intro y a h
    obtain ⟨u,hu⟩ := tagged_of_ne X (z := mix L (e a) y) h
    refine ⟨u,funext fun w => ?_⟩
    change (pointSum X).entries (mix L (e w) (tagged X u)) = (pointSum X).entries (mix L (e w) y)
    rw [← hu]
    congr 1
    funext i
    by_cases hi : i ∈ L <;> simp [mix,hi]
  have blocks : M.submatrix e e = blockDiagonal' N := by
    ext ⟨j,x⟩ ⟨k,y⟩
    change (pointSum X).entries (mix L (e ⟨j,x⟩) (e ⟨k,y⟩)) = _
    by_cases same : j = k
    · subst k
      rw [blockDiagonal'_apply_eq]
      have eq : mix L (e ⟨j,x⟩) (e ⟨j,y⟩) = tagged X ⟨j,mix L x y⟩ := by
        funext i
        by_cases hi : i ∈ L <;> simp [e,tagged,mix,hi]
      rw [eq,tagged_entry]
      rfl
    · rw [blockDiagonal'_apply_ne _ _ _ same]
      by_contra ne
      obtain ⟨u,hu⟩ := tagged_of_ne X ne
      obtain ⟨i,hi⟩ := hl
      obtain ⟨l,hl'⟩ := hr
      have left : j = u.1 := by
        simpa [e,tagged,mix,hi] using congrArg Sigma.fst (congrFun hu i)
      have right : k = u.1 := by
        simpa [e,tagged,mix,hl'] using congrArg Sigma.fst (congrFun hu l)
      exact same (left.trans right.symm)
  exact rows.trans (cols.trans ((congrArg Matrix.rank blocks).trans (block_rank N)))

#print axioms cutRank_sum
end ATG.Geo
