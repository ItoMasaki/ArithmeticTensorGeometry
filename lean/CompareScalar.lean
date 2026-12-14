import MatrixSpectrum

/-! Extending scalars preserves matrix restrictions, rank, and simultaneous
spectral evaluations. A unital homomorphism of fields is automatically
injective. Each matrix in the family may have different dimensions. -/
noncomputable section
namespace ATG.MatrixSpectrum
open Matrix

variable {K L : Type} [Field K] [Field L]
  {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

omit [Fintype p] [Fintype q] in
theorem Restricts.map {M : Matrix m n K} {N : Matrix p q K}
    (h : Restricts M N) (f : K →+* L) : Restricts (M.map f) (N.map f) := by
  obtain ⟨A,B,rfl⟩ := h
  exact ⟨A.map f,B.map f,by rw [Matrix.map_mul,Matrix.map_mul]⟩

/-- Map both factorizations through the identity at the original rank. -/
theorem rank_map (f : K →+* L) (M : Matrix m n K) : (M.map f).rank = M.rank := by
  have eq := le_antisymm ((normal M).2.map f).monotone ((normal M).1.map f).monotone
  rwa [Matrix.map_one _ f.map_zero f.map_one,rank_one,Fintype.card_fin] at eq

theorem restrict_map_iff (f : K →+* L) (M : Matrix m n K) (N : Matrix p q K) :
    Restricts (M.map f) (N.map f) ↔ Restricts M N := by
  rw [restrict_iff,restrict_iff,rank_map,rank_map]

theorem Spectrum.map_value (f : K →+* L) (φ : Spectrum K) (ψ : Spectrum L)
    (M : Matrix m n K) : ψ.value (M.map f) = φ.value M := by
  rw [ψ.unique,φ.unique,rank_map]

/-- Every tuple of evaluations by one spectral point occurs over both fields. -/
theorem joint_map {I : Type*} {a b : I → Type}
    [∀ i, Fintype (a i)] [∀ i, Fintype (b i)] (f : K →+* L)
    (M : ∀ i, Matrix (a i) (b i) K) :
    Set.range (fun ψ : Spectrum L => fun i => ψ.value ((M i).map f)) =
      Set.range (fun φ : Spectrum K => fun i => φ.value (M i)) := by
  ext v
  constructor
  · rintro ⟨ψ,rfl⟩
    exact ⟨rankPoint K,funext fun i => (Spectrum.map_value f (rankPoint K) ψ (M i)).symm⟩
  · rintro ⟨φ,rfl⟩
    exact ⟨rankPoint L,funext fun i => Spectrum.map_value f φ (rankPoint L) (M i)⟩

#print axioms Restricts.map
#print axioms rank_map
#print axioms restrict_map_iff
#print axioms Spectrum.map_value
#print axioms joint_map
end ATG.MatrixSpectrum
