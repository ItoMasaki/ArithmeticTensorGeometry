import WireOptimum
import WireBoxes

/-! Countermodels to deleting hypotheses in the v0.6.4 abstract APIs.
The arbitrary data below need not come from a tensor construction.
They make no assertion against the geometric theorems of the paper. -/
noncomputable section
namespace ATG.Wire.Obstructions

/-- Put every rule in the compatibility list. No local semiring data are
required by the abstract API itself. -/
private def bare {E T : Type} [DecidableEq T] (S : System E T) : Atlas S where
  charts := ∅
  extra := S.rules
  laws := by simp
  compatibility := Set.Subset.rfl
  cover := fun _ _ hr _ => Or.inl hr

/-- All wire identifiers coincide, including the loops. -/
def collapsed : System ℝ Unit where
  sites := fun _ => ∅
  wire := fun _ _ => ()
  ends := by simp
  load := fun _ _ => 0
  nonneg := by simp
  rules := ∅

def emptyAtlas := bare collapsed

theorem no_flat : ¬ ∃ h, emptyAtlas.Flat h := by
  rintro ⟨h,ok⟩
  have z : h () = dist (0:ℝ) 0 := ok.2.2 0 0
  have p : h () = dist (0:ℝ) 1 := ok.2.2 0 1
  norm_num [Real.dist_eq] at z p
  exact zero_ne_one (z.symm.trans p)

/-- The pointwise statement is vacuous. The real supremum convention for
the empty set makes it different from the supremum statement. -/
theorem existence_needed :
    emptyAtlas.Gathering ∧ emptyAtlas.Tested 0 ∅ () (-1) ∧
    ¬ emptyAtlas.optimum () ≤ -1 := by
  refine ⟨⟨fun h ok => (no_flat ⟨h,ok⟩).elim,fun h ok => (no_flat ⟨h,ok⟩).elim⟩,?_,?_⟩
  · intro ε he
    obtain ⟨V,sub,ho,cov,m,test⟩ := emptyAtlas.simultaneous
      (fun _ : Unit => ()) 0 ∅ (fun _ => -1) he (fun _ h ok => (no_flat ⟨h,ok⟩).elim)
    exact ⟨V,sub,ho,cov (),m,fun Y _ f h p => test Y f h p ()⟩
  · have e : {h | emptyAtlas.Flat h} = ∅ := by
      ext h
      exact ⟨fun ok => (no_flat ⟨h,ok⟩).elim,fun bad => False.elim bad⟩
    norm_num [Atlas.optimum,e]

section
open scoped Classical

/-- Every ordered pair is represented by its own wire. There is one
additional coordinate for a tensor with empty support. -/
abbrev Idx := Option (ℝ × ℝ)

def marked (extra : Set (Rule Idx)) : System ℝ Idx where
  sites := fun t => match t with
    | none => ∅
    | some (x,y) => {x,y}
  wire := fun x y => some (x,y)
  ends := by simp
  load := fun _ _ => 1
  nonneg := by simp
  rules := extra

def evaluation (a : ℝ) : Idx → ℝ
  | none => a
  | some (x,y) => dist x y

def freeAtlas := bare (marked {.positive none})

theorem free_flat (a : ℝ) (ha : 0 ≤ a) : freeAtlas.Flat (evaluation a) :=
  (freeAtlas.flat_iff _).mpr ⟨by rintro r (rfl : r = .positive none); exact ha,fun _ _ => rfl⟩

theorem no_maximum : (∃ h, freeAtlas.Flat h) ∧
    ¬ ∃ h, freeAtlas.Flat h ∧ ∀ k, freeAtlas.Flat k → k none ≤ h none := by
  refine ⟨⟨_,free_flat 0 le_rfl⟩,?_⟩
  rintro ⟨h,_,maximal⟩
  have hle : |h none| + 1 ≤ h none := maximal _ (free_flat (|h none| + 1) (by positivity))
  linarith [le_abs_self (h none)]

theorem not_compact : ¬ IsCompact {h | freeAtlas.Flat h} := by
  intro c
  obtain ⟨h,ok,top⟩ := c.exists_isMaxOn no_maximum.1 (continuous_apply none).continuousOn
  exact no_maximum.2 ⟨h,ok,fun _ hk => top hk⟩

def boundedAtlas := bare (marked {.positive none, .mono none (some (0,1))})

theorem bounded_flat (a : ℝ) (ha : 0 ≤ a) (hle : a ≤ 1) :
    boundedAtlas.Flat (evaluation a) := by
  refine (boundedAtlas.flat_iff _).mpr ⟨?_,fun _ _ => rfl⟩
  intro r hr
  rcases (show r = .positive none ∨ r = .mono none (some (0,1)) by
    simpa [marked] using hr) with rfl|rfl
  · exact ha
  · change a ≤ dist (0:ℝ) 1
    simpa [Real.dist_eq] using hle

theorem bounded_optimum : boundedAtlas.optimum none = 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_,bounded_flat 1 zero_le_one le_rfl,rfl⟩,?_⟩
  rintro _ ⟨h,ok,rfl⟩
  have le : h none ≤ h (some (0,1)) :=
    ((boundedAtlas.flat_iff _).mp ok).1 (.mono none (some (0,1))) (by simp [marked])
  have e : h (some (0,1)) = dist (0:ℝ) 1 := ok.2.2 0 1
  simpa [e,Real.dist_eq] using le

/-- Even a finite attained optimum and exact wire values do not imply
the reverse test if some flats violate the gathering bound. -/
theorem gathering_needed :
    (∃ h, boundedAtlas.Flat h) ∧ ¬ boundedAtlas.Gathering ∧
    boundedAtlas.Tested 0 ∅ none 0 ∧ ¬ boundedAtlas.optimum none ≤ 0 := by
  have one := bounded_flat 1 zero_le_one le_rfl
  refine ⟨⟨_,one⟩,?_,?_,by norm_num [bounded_optimum]⟩
  · intro g
    have bad := g.move _ one 0 none
    norm_num [evaluation,marked] at bad
  · intro ε he
    refine ⟨{0},by simp,by simp,by simp [marked],0,?_⟩
    intro Y inst f h p
    have le := p.gather 0 (by simp) none (by simp [marked])
    simp [marked] at le
    simpa using le.trans he.le
end

open ATG.Modular ATG.ErrorSpectrum

/-- A proposed cost and an unrelated scalar upper bound need a comparison
such as the box estimate even at zero error and positive theta. -/
theorem arbitrary_cost_fails :
    0 < theta 0 0 1 ∧ ¬ theta 0 0 1 * (1-0) ≤
      alpha 0*0 + beta 0 1*0 + 1*entropy (theta 0 0 1) (alpha 0) (beta 0 1) := by
  norm_num [theta,alpha,beta,entropy]

#print axioms existence_needed
#print axioms no_maximum
#print axioms not_compact
#print axioms gathering_needed
#print axioms arbitrary_cost_fails
end ATG.Wire.Obstructions

namespace ATG.Flux.Obstructions
open MeasureTheory Filter Asymptotics ATG.Boundary

/-- The line directions −1 and +1 carry counting measure. Terminal
coordinates are 0 and 1 and each chamber reads its own endpoint. -/
def line : Geometry (Measure.count : Measure Bool) Bool Bool where
  pole := fun d j => if j then (if d then 1 else -1) else 0
  terminal := fun j d => if j then (if d then 1 else -1) else 0
  pick := id
  reads := fun j d => decide (j = d)
  hv := fun _ => Integrable.of_finite
  hx := fun _ => Integrable.of_finite
  best := Eventually.of_forall (by intro d q h; cases d <;> cases q <;> norm_num at *)
  high := by
    intro j
    apply Eventually.of_forall
    intro d
    cases d <;> cases j <;> norm_num

theorem line_flux (n : ℕ) : line.flux (fun _ => (n:ℝ)) = n := by
  unfold Geometry.flux
  rw [integral_fintype _ Integrable.of_finite]
  simp [Fintype.sum_bool, Measure.real, line]

/-- A full diagonal alphabet with 2^n symbols. Each input reading is
the projection onto its one specified terminal. -/
abbrev Words (n : ℕ) := Fin (2^n)

def reading (n : ℕ) (p : Bool) :
    Words n ≃ Incoming (fun _ => Words n) line.reads p where
  toFun x _ := x
  invFun w := w ⟨p,by simp [line]⟩
  left_inv _ := rfl
  right_inv w := by
    funext j
    have h : (⟨p,by simp [line]⟩ : {j // line.reads j p = true}) = j :=
      Subtype.ext (of_decide_eq_true j.property).symm
    exact congrArg w h

theorem word_bits (n : ℕ) : bits (Words n) = n := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp [Words,bits,Real.log_pow,h]

theorem growth :
    (fun n : ℕ => ∑ _ : Bool, bits (Words n)) =O[atTop] (fun n : ℕ => (n:ℝ)) := by
  simpa [Fintype.sum_bool,two_mul,word_bits] using
    ((isBigO_refl (fun n : ℕ => (n:ℝ)) atTop).const_mul_left (2:ℝ))

/-- The geometric data and bijections are valid. A budget of zero is
unrelated to the tensor and cannot follow from them. -/
theorem linear_gap :
    ¬ (fun n => max 0 (line.flux (fun _ => bits (Words n)) - 0))
      =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  simp only [word_bits,line_flux,sub_zero,max_eq_right (Nat.cast_nonneg _)]
  apply isLittleO_irrefl
  exact (eventually_gt_atTop 0).frequently.mono (fun n hn => Nat.cast_ne_zero.mpr hn.ne')

theorem no_preparation :
    ¬ Nonempty (line.Preparation id (fun n _ => bits (Words n))
      (fun n => bits (Words n)) (fun _ => 0)) := by
  rintro ⟨prep⟩
  exact linear_gap (line.boundary_flux_of_projection
    (fun n _ => Words n) Words reading (fun _ => 0) growth prep)

theorem no_assembly :
    ¬ Nonempty (line.Assembly id (fun n _ => bits (Words n))
      (fun n => bits (Words n)) (fun _ => 0)) := by
  rintro ⟨assembly⟩
  exact no_preparation ⟨line.prepare assembly⟩

#print axioms line_flux
#print axioms growth
#print axioms linear_gap
#print axioms no_preparation
#print axioms no_assembly
end ATG.Flux.Obstructions
