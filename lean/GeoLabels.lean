import GeoCut

/-! The two sides of a cut must agree on each crossing label. A label
confined to one side imposes only a consistency test on that side. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [DecidableEq ι] (L : Finset ι) (S : I → Finset ι) (t : I → ℕ)

private abbrev Tags := (p : {i // Cross L (S i)}) → Fin (2^t p.val)

private abbrev Input := Key (Readings S (fun i => 2^t i))

private def checks (side : ι → Prop) (x : Input S t) (w : Tags L S t) : Prop :=
  (∀ p i j (hi : i ∈ S p) (hj : j ∈ S p), side i → side j → x i p hi = x j p hj) ∧
  (∀ p (h : Cross L (S p)) i (hi : i ∈ S p), side i → x i p hi = w ⟨p,h⟩)

private def fillTag (w : Tags L S t) : Input S t :=
  fun _ p _ => if h : Cross L (S p) then w ⟨p,h⟩ else ⟨0,by positivity⟩

private theorem minor_entry (w z : Tags L S t) :
    Agree S (fun i => 2^t i) (mix L (fillTag L S t w) (fillTag L S t z)) ↔ w = z := by
  constructor
  · intro h
    funext p
    obtain ⟨i,hi,il⟩ := p.property.1
    obtain ⟨j,hj,jr⟩ := p.property.2
    simpa [mix,il,jr,fillTag,p.property] using h p.val i j hi hj
  · rintro rfl p i j hi hj
    simp [mix,fillTag]

private theorem check_entry (x y : Input S t) (w : Tags L S t)
    (hl : checks L S t (· ∈ L) x w) (hr : checks L S t (· ∉ L) y w) :
    Agree S (fun i => 2^t i) (mix L x y) := by
  intro p i j hi hj
  by_cases il : i ∈ L <;> by_cases jl : j ∈ L <;> simp only [mix,il,jl,if_pos,if_neg,not_false_eq_true]
  · exact hl.1 p i j hi hj il jl
  · have c : Cross L (S p) := ⟨⟨i,hi,il⟩,⟨j,hj,jl⟩⟩
    exact (hl.2 p c i hi il).trans (hr.2 p c j hj jl).symm
  · have c : Cross L (S p) := ⟨⟨j,hj,jl⟩,⟨i,hi,il⟩⟩
    exact (hr.2 p c i hi il).trans (hl.2 p c j hj jl).symm
  · exact hr.1 p i j hi hj il jl

private theorem choose_tag (x y : Input S t)
    (h : Agree S (fun i => 2^t i) (mix L x y)) :
    ∃ w : Tags L S t, checks L S t (· ∈ L) x w ∧ checks L S t (· ∉ L) y w ∧
      ∀ z, checks L S t (· ∈ L) x z → z = w := by
  choose site mem left using fun p : {i // Cross L (S i)} => p.property.1
  let w : Tags L S t := fun p => x (site p) p.val (mem p)
  refine ⟨w,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro p i j hi hj il jl
    simpa [mix,il,jl] using h p i j hi hj
  · intro p c i hi il
    simpa [mix,il,left,w] using h p i (site ⟨p,c⟩) hi (mem ⟨p,c⟩)
  · intro p i j hi hj ir jr
    simpa [mix,ir,jr] using h p i j hi hj
  · intro p c i hi ir
    simpa [mix,ir,left,w] using h p i (site ⟨p,c⟩) hi (mem ⟨p,c⟩)
  · intro z hz
    funext p
    exact (hz.2 p.val p.property (site p) (mem p) (left p)).symm

variable [Fintype I] [DecidableEq I]

theorem label_blocks :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α),
      Fintype.card α = 2^(∑ i, if Cross L (S i) then t i else 0) ∧
      Nonempty (Minor L (target S t).entries α) ∧
      Nonempty (Blocks L (target S t).entries α) := by
  let left : Input S t → Tags L S t → ℚ :=
    fun x w => if checks L S t (· ∈ L) x w then 1 else 0
  let right : Input S t → Tags L S t → ℚ :=
    fun y w => if checks L S t (· ∉ L) y w then 1 else 0
  refine ⟨Tags L S t,inferInstance,inferInstance,?_,
    ⟨fillTag L S t,fillTag L S t,?_⟩,⟨left,right,?_,?_,?_⟩⟩
  · rw [Fintype.card_pi]
    simp only [Fintype.card_fin,prod_pow_eq_pow_sum]
    congr 1
    rw [← sum_filter, sum_subtype (univ.filter (fun i => Cross L (S i))) (p := fun i => Cross L (S i)) (by simp)]
  · intro i j
    change (if Agree S _ _ then _ else _) = _
    simp [minor_entry]
  · intro x w
    unfold left
    split
    · exact Height.one _
    · exact Height.zero _
  · intro y w
    unfold right
    split
    · exact Height.one _
    · exact Height.zero _
  · intro x y
    change (if Agree S (fun i => 2^t i) (mix L x y) then 1 else 0) = _
    split
    · rename_i h
      obtain ⟨w,hl,hr,uniq⟩ := choose_tag L S t x y h
      rw [sum_eq_single w]
      · simp [left,right,hl,hr]
      · intro z _ ne
        have nz := mt (uniq z) ne
        simp [left,nz]
      · simp
    · rename_i h
      symm
      apply sum_eq_zero
      intro w _
      by_cases hl : checks L S t (· ∈ L) x w
      · have hr := mt (check_entry L S t x y w hl) h
        simp [right,hr]
      · simp [left,hl]

#print axioms label_blocks
end ATG.Geo
