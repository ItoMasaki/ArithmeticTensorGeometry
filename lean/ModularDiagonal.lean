import PrecisionRatePoint

/-! Normalization and restriction of binary diagonals. A forgotten site
sums over both letters. As long as one site is retained, exactly one
coherent input survives for each coherent output. -/
noncomputable section
namespace ATG.Precision.ModularPoint
open ATG.ModOrder ATG.Lift Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : ModularPoint ι)

omit [Fintype ι] [DecidableEq ι] in
private theorem small_entry {s : Finset ι} (hs : s.card ≤ 1)
    (m : ℕ) (z : Key (diag s m).axis) : (diag s m).entries z = 1 := by
  rw [diag_entry]
  apply if_pos
  intro i j hi hj
  obtain rfl := card_le_one.mp hs i hi j hj
  rfl

theorem diag_small {s : Finset ι} (hs : s.card ≤ 1) : P.Φ (diag s 1) = 1 := by
  have eq : P.Φ (diag s 1) = P.Φ (diag s 0) := by
    apply le_antisymm
    · apply P.mono
      apply Rel.reindex (diag s 0).dyadic (fun _ _ _ => 0)
      intro x
      rw [small_entry hs,small_entry hs]
    · apply P.mono
      apply Rel.reindex (diag s 1).dyadic (fun _ _ _ => 0)
      intro x
      rw [small_entry hs,small_entry hs]
  rw [eq,P.on_diag,pow_zero]

theorem one_le_diag (s : Finset ι) : 1 ≤ P.Φ (diag s 1) := by
  rw [← P.diag_small (s := ∅) (by simp)]
  apply P.mono
  apply Rel.reindex (diag s 1).dyadic (fun _ _ _ => 0)
  intro x
  rw [small_entry (by simp),diag_entry,if_pos (fun _ _ _ _ => rfl)]

private theorem restrict_diag {s t : Finset ι} (hs : s ⊆ t) (hne : s.Nonempty) :
    diag s 1 ≤ diag t 1 := by
  obtain ⟨a,ha⟩ := hne
  let f : Maps (diag s 1).axis (diag t 1).axis Unit :=
    fun i _ x y => if ∀ h : i ∈ s, x h = y (hs h) then 1 else 0
  have hf : Bounded 0 f := by
    intro i j x y
    unfold f
    split
    · exact Height.one _
    · exact Height.zero _
  apply Rel.of_exact (diag s 1).dyadic (diag t 1).dyadic hf
  funext x
  let y : Key (diag t 1).axis := fun _ _ => x a ha
  unfold run
  rw [Fintype.sum_unique,sum_eq_single y]
  · rw [diag_entry t,if_pos (fun _ _ _ _ => rfl),mul_one,diag_entry s]
    split
    · rename_i h
      exact prod_eq_one fun i _ => if_pos (fun hi => h i a hi ha)
    · rename_i h
      obtain ⟨i,hi,ne⟩ : ∃ i, ∃ hi : i ∈ s, x i hi ≠ x a ha := by
        by_contra! eq
        exact h (fun i j hi hj => (eq i hi).trans (eq j hj).symm)
      exact prod_eq_zero (mem_univ i) (if_neg (fun e => ne (e hi)))
  · intro z _ ne
    rw [diag_entry]
    split
    · rename_i eq
      have mismatch : x a ha ≠ z a (hs ha) := by
        intro same
        exact ne (funext fun i => funext fun h => (eq i a h (hs ha)).trans same.symm)
      rw [prod_eq_zero (mem_univ a)
        (show f a default (x a) (z a) = 0 from if_neg (fun e => mismatch (e ha))),zero_mul]
    · exact mul_zero _
  · simp

theorem diag_mono {s t : Finset ι} (hs : s ⊆ t) :
    P.Φ (diag s 1) ≤ P.Φ (diag t 1) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [P.diag_small (by simp)]
    exact P.one_le_diag t
  exact P.mono (restrict_diag hs hne)

/-- Two copies of the unit tensor give the full binary diagonal. -/
theorem diag_univ [Nonempty ι] : P.Φ (diag univ 1) = 2 := by
  let S (_ : Fin 2) := (univ : Finset ι)
  let x (_ : Fin 2) := 0
  let e (i : ι) : (diag univ 1).axis i ≃ (supply S x 0).axis i :=
    { toFun := fun z => (0,⟨z (mem_univ i),fun _ => 0⟩)
      invFun := fun z _ => z.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨j,p,v⟩
        have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        have hv : v = fun _ => 0 := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
        rw [hj,hv]
      }
  have eq : P.Φ (diag univ 1) = P.Φ (supply S x 0) := by
    apply P.congr e
    intro u
    rw [diag_entry,supply_entry]
    split <;> split
    · rfl
    · rename_i h no
      exfalso
      apply no
      obtain ⟨a⟩ := ‹Nonempty ι›
      refine ⟨0,u a (mem_univ a),0,fun i => ?_⟩
      change ((0,⟨u i (mem_univ i),fun _ => 0⟩) : SupplyAxis S x 0 i) = _
      rw [h i a (mem_univ i) (mem_univ a)]
    · rename_i no hw
      obtain ⟨_,p,_,h⟩ := hw
      have eq (k : ι) : u k (mem_univ k) = p :=
        congrArg (fun z : SupplyAxis S x 0 k => z.2.1) (h k)
      exact (no (fun i j _ _ => (eq i).trans (eq j).symm)).elim
    · rfl
  rw [eq,P.on_supply]
  have val (p : Fin 2) : P.Φ (diag (S p) (x p)) = 1 := (P.on_diag (S p) 0).trans (pow_zero _)
  simp [val]

#print axioms diag_small
#print axioms one_le_diag
#print axioms diag_mono
#print axioms diag_univ
end ATG.Precision.ModularPoint
