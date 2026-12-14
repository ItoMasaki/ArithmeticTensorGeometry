import LiftSharedWalk

/-! Choose high digits at each local block key once. Even the high-position
set and the cutoff depend only on the common index p. -/
noncomputable section
namespace ATG.Shared.Schedule
open Finset ATG.Radix ATG.ModOrder ATG.Lift
variable {I : Type} [Fintype I] [DecidableEq I] {D : ℕ}

def digit (hd : 2 ≤ D) (M : ℕ) (z : ℤ) := (integerDigits hd M z).choose

theorem fixedExpand (hd : 2 ≤ D) (M q : ℕ) (Z P : I → ℤ) :
      (∏ i, (Z i + (D : ℤ)^q * P i)) =
      ∑ p : I → Fin (M+2), (D : ℤ)^degree q p *
        ((∏ i ∈ activePos p, coeff (Z i) (digit hd M (P i)) (p i)) * ∏ i ∈ (activePos p)ᶜ, Z i) := by
  let a := fun i => digit hd M (P i)
  have eq (i : I) : P i = ∑ j, (D : ℤ)^j.val * a i j :=
    (integerDigits hd M (P i)).choose_spec.2
  have entry (i : I) : Z i + (D : ℤ)^q * P i =
      ∑ j, (D : ℤ)^place q j * coeff (Z i) (digit hd M (P i)) j := by
    conv_rhs => rw [Fin.sum_univ_succ]
    conv_lhs => rw [eq i,mul_sum]
    simp [place,coeff,pow_add,mul_assoc]
    rfl
  simp only [entry]

  rw [prod_univ_sum (κ := fun _ => Fin (M+2)) (fun _ => univ)
    (fun i j => (D : ℤ)^place q j * coeff (Z i) (digit hd M (P i)) j),Fintype.piFinset_univ]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,← prod_mul_prod_compl (activePos p)
    (fun i => coeff (Z i) (digit hd M (P i)) (p i))]
  have zero (i : I) (hi : i ∈ (activePos p)ᶜ) : p i = 0 := by
    apply Fin.ext
    simpa [activePos] using hi
  exact congrArg (_ * ·) (congrArg (_ * ·)
    (prod_congr rfl fun i hi => by simp [zero i hi,coeff]))


variable {P : Type} [Fintype P] (S : Schedule P)

def whole (hd : 2 ≤ S.D) (Q g : ℕ) (v : Values I P) (N : I → ℝ) (Z H : I → ℤ) : ℝ :=
  ∑ p ∈ survivors I S.M Q,
    (∏ i ∈ activePos p, (coeff (Z i) (digit hd S.M (H i)) (p i) : ℝ)) *
    S.start v N g (activePos p)ᶜ (degree Q p)

theorem whole_near (hd : 2 ≤ S.D) (Q g : ℕ) (v : Values I P) (N : I → ℝ)
    (Z H : I → ℤ) (E : ℝ)
    (build : ∀ (t : Finset I) (d : ℕ) (u : ℤ), t.card*Q ≤ d → d < S.M →
      |u| ≤ (S.D : ℤ)^t.card →
      S.Near ((S.D : ℝ)^(d : ℤ) * u * ∏ i ∈ tᶜ, (Z i : ℝ))
        (u * S.start v N g tᶜ d) E) :
    S.Near (∏ i, ((Z i : ℝ) + (S.D : ℝ)^Q * H i))
      (S.whole hd Q g v N Z H) ((survivors I S.M Q).card * E) := by
  let a := fun i => digit hd S.M (H i)
  let U := fun p : I → Fin (S.M+2) => ∏ i ∈ activePos p, coeff (Z i) (a i) (p i)
  let f := fun p : I → Fin (S.M+2) => (S.D : ℤ)^degree Q p *
    (U p * ∏ i ∈ (activePos p)ᶜ, Z i)
  have cast : (∏ i, ((Z i : ℝ) + (S.D : ℝ)^Q * H i)) = ∑ p, (f p : ℝ) := by
    rw [← Int.cast_sum,show (∑ p, f p) = _ from (fixedExpand hd S.M Q Z H).symm]
    push_cast
    rfl
  rw [cast,← sum_filter_add_sum_filter_not univ (fun p => degree Q p < S.M)
    (fun p => (f p : ℝ))]
  have kept : S.Near (∑ p ∈ survivors I S.M Q, (f p : ℝ)) (S.whole hd Q g v N Z H)
      ((survivors I S.M Q).card * E) := by
    unfold whole
    apply sumNear
    intro p hp
    have live := (mem_filter.mp hp).2
    obtain ⟨count,bound⟩ := highBounds p Z a
      (fun i => (integerDigits hd S.M (H i)).choose_spec.1) live
    have cert := build (activePos p) (degree Q p) (U p) count live bound
    rw [zpow_natCast,mul_assoc] at cert
    simpa only [f,U,a,Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_natCast] using cert
  let T := univ.filter (fun p : I → Fin (S.M+2) => ¬degree Q p < S.M)
  have dv : (S.D : ℤ)^S.M ∣ ∑ p ∈ T, f p := by
    apply dvd_sum
    intro p hp
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt (mem_filter.mp hp).2)) _
  obtain ⟨z,hz⟩ := dv
  obtain ⟨k,hk⟩ := kept
  refine ⟨k+z,?_⟩
  rw [← Int.cast_sum T,hz,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_add,mul_add,
    add_right_comm ((S.D : ℝ)^S.M * k),add_sub_add_right_eq_sub]
  exact hk

#print axioms whole_near
end ATG.Shared.Schedule
