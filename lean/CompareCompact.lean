import CompareBase
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-! Pointwise compactness of all monotone semiring homomorphisms.
The semiring can be uncountable. A common gap and a single integral
multiplier work simultaneously at all points. -/
namespace ATG.Strassen
variable {A : Type*} [CommSemiring A] {r : A → A → Prop}

theorem closed (r : A → A → Prop) :
    IsClosed (Set.range fun f : Point r => (f.val : A → ℝ)) := by
  have describe : (Set.range fun f : Point r => (f.val : A → ℝ)) =
      {g : A → ℝ | g 0 = 0 ∧ g 1 = 1 ∧
        (∀ x y, g (x+y) = g x + g y) ∧
        (∀ x y, g (x*y) = g x * g y) ∧
        (∀ x y, r x y → g x ≤ g y)} := by
    ext g
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨map_zero f.val, map_one f.val, map_add f.val, map_mul f.val, fun _ _ => f.mono⟩
    · rintro ⟨zero,one,add,mul,mono⟩
      let φ : A →+* ℝ := {
        toFun := g
        map_zero' := zero
        map_one' := one
        map_add' := add
        map_mul' := mul }
      exact ⟨⟨φ,fun {a b} => mono a b⟩,rfl⟩
  rw [describe]
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const) ?_
  refine IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const) ?_
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))) ?_
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (continuous_apply _) ((continuous_apply x).mul (continuous_apply y))) ?_
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply x) (continuous_apply y)

theorem compact (h : Laws r) :
    IsCompact (Set.range fun f : Point r => (f.val : A → ℝ)) := by
  choose N hN using h.bound
  have box : IsCompact (Set.univ.pi fun a : A => Set.Icc (0:ℝ) (N a : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply box.of_isClosed_subset (closed r)
  rintro _ ⟨f,rfl⟩ a _
  exact ⟨(map_zero f.val).symm.trans_le (f.mono (h.zero a)),
    (f.mono (hN a)).trans_eq (map_natCast f.val _)⟩

/-- In the empty case every positive gap works. In the nonempty case
the minimum of the positive continuous difference is itself positive. -/
theorem uniform_gap (h : Laws r) {x y : A}
    (strict : ∀ f : Point r, f.val x < f.val y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Point r, f.val x + ε ≤ f.val y := by
  by_cases existsPoint : Nonempty (Point r)
  · obtain ⟨p⟩ := existsPoint
    have cont : Continuous (fun g : A → ℝ => g y - g x) :=
      (continuous_apply y).sub (continuous_apply x)
    obtain ⟨_,⟨f,rfl⟩,minim⟩ :=
      (compact h).exists_isMinOn ⟨_,p,rfl⟩ cont.continuousOn
    refine ⟨f.val y - f.val x,sub_pos.mpr (strict f),fun g => ?_⟩
    exact (le_sub_iff_add_le').mp (minim (show (g.val : A → ℝ) ∈
      Set.range (fun f : Point r => (f.val : A → ℝ)) from ⟨g,rfl⟩))
  · exact ⟨1,zero_lt_one,fun f => (existsPoint ⟨f⟩).elim⟩

theorem uniform_multiple (h : Laws r) {x y : A}
    (strict : ∀ f : Point r, f.val x < f.val y) :
    ∃ n : ℕ, 0 < n ∧ ∀ f : Point r, f.val ((n:A)*x+1) ≤ f.val ((n:A)*y) := by
  obtain ⟨ε,hε,gap⟩ := uniform_gap h strict
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have pos : (0:ℝ) < n := (one_div_pos.mpr hε).trans hn
  refine ⟨n,Nat.cast_pos.mp pos,fun f => ?_⟩
  rw [map_add,map_one,map_mul,map_mul,map_natCast]
  exact (add_le_add_left ((div_lt_iff₀ hε).mp hn).le _).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (gap f) pos.le)

#print axioms closed
#print axioms compact
#print axioms uniform_gap
#print axioms uniform_multiple
end ATG.Strassen
