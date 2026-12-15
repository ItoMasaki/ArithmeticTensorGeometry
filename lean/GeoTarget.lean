import GeoFinite
import GeoGrowth
import GeoEndpoints
import GeoStar

/-! TargetTest at the prescribed scale for oriented demands. The
fixed readers need not lie on the same side of every cut. They must
be ordered consistently when a positive-weight cut splits the label. -/
noncomputable section
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Filter Real
open scoped Classical

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] [DecidableEq I] [Nonempty I]
    {S : I → Finset ι} {a b : I → ι} {P : Cuts ι}

omit [DecidableEq I] in
/-- Only the demand family must admit ordered endpoints. The menu of
branches on the right can have entirely different supports. -/
theorem target_quote {A : Type} [Fintype A] [DecidableEq A] {T : A → Finset ι}
    {u v : A → ι} (hp : 0 < width P.w univ)
    (ha : ∀ i, u i ∈ T i) (hb : ∀ i, v i ∈ T i) (o : Oriented P T u v)
    {t : A → ℕ} {x : I → ℕ} {k : ℕ} (rel : target T t ≤ supply S x k) :
    ∑ i, (t i : ℝ) * width P.w (T i) ≤ P.quoteSupply S x k := by
  have sub := (endpoints_le T t u v ha hb).trans rel
  let D := ∑ i, t i
  let B := (supply S x k).axis
  let m := ∑ i, Fintype.card (B i)
  apply (div_le_div_iff_of_pos_right hp).mp
  apply (rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
  apply growth_real (by positivity)
  intro r hr
  obtain ⟨K,tests⟩ := sub.2.2 r hr (2+D) (by omega)
  refine ⟨2*(Fintype.card ι*K+m),?_⟩
  filter_upwards [tests,eventually_gt_atTop 0] with n test hn
  obtain ⟨J,inst,f,count,bound,acc⟩ := test
  have tiny : 4 * (2^D)^n ≤ 2^((2+D)*n) := by
    rw [add_mul,pow_add,pow_mul 2 D n]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2 ≤ 2*n by omega))
  refine ⟨Fintype.card J,count,?_⟩
  rw [mul_assoc 2,add_mul,mul_assoc (Fintype.card ι)]
  exact Route.finite_price hp ha hb o f bound (key_size B n) acc
    (Nat.mul_pos (by omega) hn) tiny

theorem oriented_target (hp : 0 < width P.w univ)
    (ha : ∀ i, a i ∈ S i) (hb : ∀ i, b i ∈ S i)
    (o : Oriented P S a b) : P.TargetTest S :=
  fun _ _ _ rel => target_quote hp ha hb o rel

theorem line_target (z : ι → ℝ) (S : I → Finset ι) (hs : ∀ i, (S i).Nonempty)
    (hp : 0 < width (line z).w univ) : (line z).TargetTest S := by
  obtain ⟨a,b,ha,hb,o⟩ := line_oriented z S hs
  exact oriented_target hp ha hb o

theorem star_target (P : Cuts ι) (hp : 0 < width P.w univ) (c : ι) (b : I → ι) :
    P.TargetTest (fun i => {c,b i}) := by
  obtain ⟨Q,eq,o⟩ := star_oriented P c b
  have pos : 0 < width Q.w univ := (eq _).symm ▸ hp
  have test := oriented_target pos (fun _ => by simp) (fun _ => by simp) o
  simpa only [Cuts.TargetTest,Cuts.quoteSupply,eq] using test

#print axioms target_quote
#print axioms oriented_target
#print axioms line_target
#print axioms star_target
end ATG.Geo
