import ModularMatrix
import ModularRank

/-! Regroup every witness into two local maps. The repeated coordinates
of a whole-key flattening must be pinned on the unused side, or the
contraction sum would count each source entry many times. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder Finset Filter

variable {ι J : Type} [DecidableEq ι] {A B : ι → Type} {L : Finset ι}

/-- Pair the two full keys of the cut matrix as a two-site tensor. -/
def onCut [Fintype ι] (L : Finset ι) (X : Based ι) : Based Bool where
  axis _ := Key X.axis
  finite _ := inferInstance
  entries z := X.entries (mix L (z true) (z false))
  dyadic := by
    obtain ⟨h,hh⟩ := X.dyadic
    exact ⟨h,fun _ => hh _⟩

private def splitKeys (L : Finset ι) (B : ι → Type) : Key B × Key B ≃ Key B × Key B :=
  let e (p : Key B × Key B) := (mix L p.1 p.2,mix L p.2 p.1)
  have h : ∀ p, e (e p) = p := by
    rintro ⟨u,v⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ L <;> simp [e,mix,hi]
  ⟨e,e,h,h⟩

/-- A default only needs to be chosen when the input really has a key. -/
private def pin (y : Key B) : Key B := Classical.choice (Nonempty.intro y)

omit [DecidableEq ι] in
private theorem pin_eq (y z : Key B) : pin y = pin z := rfl

variable [Fintype ι]
open scoped Classical in
private def grouped (L : Finset ι) (f : Maps A B J) :
    Maps (fun _ : Bool => Key A) (fun _ => Key B) J :=
  fun t j x y => if t then
      if ∀ i ∉ L, y i = pin y i then ∏ i, if i ∈ L then f i j (x i) (y i) else 1 else 0
    else
      if ∀ i ∈ L, y i = pin y i then ∏ i, if i ∈ L then 1 else f i j (x i) (y i) else 0

private theorem bounded_grouped (L : Finset ι) {h : ℕ} {f : Maps A B J} (hf : Bounded h f) :
    Bounded (Fintype.card ι*h) (grouped L f) := by
  intro t j x y
  cases t <;> simp only [grouped,Bool.false_eq_true,if_false,if_true]
  · split
    · apply Height.prod
      intro i
      split
      · exact Height.one _
      · exact hf i j _ _
    · exact Height.zero _
  · split
    · apply Height.prod
      intro i
      split
      · exact hf i j _ _
      · exact Height.one _
    · exact Height.zero _

open scoped Classical in
private theorem grouped_term (L : Finset ι) (f : Maps A B J) (Y : Tensor B)
    (j : J) (x z : Key A) (y w : Key B) :
    grouped L f true j x (mix L y w) * grouped L f false j z (mix L w y) *
        Y (mix L (mix L y w) (mix L w y)) =
      if w = pin y then (∏ i, f i j (mix L x z i) (y i)) * Y y else 0 := by
  have eq : mix L (mix L y w) (mix L w y) = y := by
    funext i
    by_cases hi : i ∈ L <;> simp [mix,hi]
  rw [eq]
  simp only [grouped,Bool.false_eq_true,if_false,if_true]
  rw [pin_eq (mix L y w) y,pin_eq (mix L w y) y]
  split
  · rename_i hl
    split
    · rename_i hr
      have hw : w = pin y := by
        funext i
        by_cases hi : i ∈ L
        · simpa [mix,hi] using hr i hi
        · simpa [mix,hi] using hl i hi
      rw [if_pos hw,← prod_mul_distrib]
      congr 1
      exact prod_congr rfl fun i _ => by by_cases hi : i ∈ L <;> simp [mix,hi]
    · rename_i hr
      have ne : w ≠ pin y := by
        rintro rfl
        exact hr fun i hi => by simp [mix,hi]
      simp [ne]
  · rename_i hl
    have ne : w ≠ pin y := by
      rintro rfl
      exact hl fun i hi => by simp [mix,hi]
    simp [ne]

variable [∀ i, Fintype (B i)] [Fintype J]

private theorem run_grouped (L : Finset ι) (f : Maps A B J) (Y : Tensor B)
    (x : Bool → Key A) :
    run (grouped L f) (fun y => Y (mix L (y true) (y false))) x =
      run f Y (mix L (x true) (x false)) := by
  classical
  apply sum_congr rfl
  intro j _
  rw [← Equiv.sum_comp ((splitKeys L B).trans (boolKeys (fun _ => Key B))),Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fintype.prod_bool]
  change (∑ w : Key B, grouped L f true j (x true) (mix L y w) *
      grouped L f false j (x false) (mix L w y) * Y (mix L (mix L y w) (mix L w y))) = _
  simp [grouped_term]

private theorem power_onCut (L : Finset ι) (X : Based ι) (n : ℕ)
    (x : Key (Axis (onCut L X).axis n)) :
    power (onCut L X).entries n x =
      power X.entries n (mix L ((transposeKeys X.axis n).symm (x true))
        ((transposeKeys X.axis n).symm (x false))) := by
  apply prod_congr rfl
  intro j _
  change X.entries (mix L (x true j) (x false j)) = _
  apply congrArg X.entries
  funext i
  by_cases hi : i ∈ L <;> simp [mix,hi,transposeKeys]

private def regroup (L : Finset ι) (X Y : Based ι) (n : ℕ)
    (f : Maps (Axis X.axis n) (Axis Y.axis n) J) :
    Maps (Axis (onCut L X).axis n) (Axis (onCut L Y).axis n) J :=
  fun t j x y => grouped L f t j ((transposeKeys X.axis n).symm x)
    ((transposeKeys Y.axis n).symm y)

private theorem run_regroup (L : Finset ι) (X Y : Based ι) (n : ℕ)
    (f : Maps (Axis X.axis n) (Axis Y.axis n) J)
    (x : Key (Axis (onCut L X).axis n)) :
    run (regroup L X Y n f) (power (onCut L Y).entries n) x =
      run f (power Y.entries n) (mix L ((transposeKeys X.axis n).symm (x true))
        ((transposeKeys X.axis n).symm (x false))) := by
  rw [← run_grouped L f (power Y.entries n) (fun t => (transposeKeys X.axis n).symm (x t))]
  refine sum_congr rfl fun _ _ => ?_
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl Bool) (transposeKeys Y.axis n).symm)
  intro y
  rw [power_onCut]
  rfl

/-- This uses exactly the same copies and accuracy. The height per
regrouped map grows by at most the number of original sites. -/
theorem onCut_mono (L : Finset ι) : Monotone (onCut L) := by
  intro X Y rel
  change Rel X.entries Y.entries at rel
  refine ⟨(onCut L X).dyadic,(onCut L Y).dyadic,fun r hr c hc => ?_⟩
  obtain ⟨K,tests⟩ := rel.2.2 r hr c hc
  refine ⟨Fintype.card ι * K,?_⟩
  filter_upwards [tests] with n test
  obtain ⟨J,_,f,count,bound,acc⟩ := test
  refine ⟨J,inferInstance,regroup L X Y n f,count,?_,?_⟩
  · rw [mul_assoc]
    exact fun t j x y => bounded_grouped L bound t j _ _
  intro x
  rw [power_onCut,run_regroup]
  exact acc _

theorem cutRank_mono (L : Finset ι) : Monotone (cutRank L) :=
  fun X Y rel => (bool_rel_iff (onCut L X) (onCut L Y)).mp (onCut_mono L rel)

#print axioms onCut_mono
#print axioms cutRank_mono
end ATG.Geo
