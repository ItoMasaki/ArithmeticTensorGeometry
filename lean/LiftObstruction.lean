import LiftShared
import LiftMatrixNoise
import LiftRates

/-! The evaluation and coordinate-selection laws of Spectrum alone do
not imply the lifting lemma. The empty family would compare a shared bit
to a singleton. A rank bound for every finite modular witness rules this
out, even with two simultaneous errors. -/
noncomputable section
namespace ATG.Lift.Pair
open ATG.ModOrder ATG.Precision ATG.Lift.Shared Matrix Filter Finset

private theorem grid_noise {h q : ℕ} {u v : ℚ} (hu : u = 1 ∨ u = 0)
    (hv : ∃ z : ℤ, v * 2^h = z) (close : Close q u v) :
    Noise true 2 h q u (v : ℝ) := by
  obtain ⟨w,hw⟩ := hv
  obtain ⟨g,l,⟨z,rfl⟩,low,eq⟩ := close
  have int : ∃ a : ℤ, u = a := by
    rcases hu with rfl | rfl
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  obtain ⟨a,ha⟩ := int
  have denom : (2:ℚ)^h*l = ↑((2:ℤ)^h*a - w - 2^h*(2^q*z)) := by
    push_cast
    rw [← ha,eq,← hw]
    ring
  refine ⟨z,(l:ℝ),?_,?_,(2:ℤ)^h*a - w - 2^h*(2^q*z),?_⟩
  · rw [eq]
    simp
  · rw [Real.norm_eq_abs]
    unfold Low at low
    have hr := (Rat.cast_le (K := ℝ)).mpr low
    push_cast at hr
    exact hr
  · have hr := congrArg (fun x : ℚ => (x:ℝ)) denom
    push_cast at hr ⊢
    exact hr

private theorem factor_bound {α J : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype J] {q h : ℕ} (hq : 0 < q) (tiny : 4 * Fintype.card α ≤ 2^q)
    (F G : α → J → ℚ) (hf : ∀ i j, Height h (F i j)) (hg : ∀ i j, Height h (G i j))
    (acc : ∀ u v, Close q (if u = v then 1 else 0) (∑ j, F u j * G v j)) :
    Fintype.card α ≤ 4*(2+(h+h))*Fintype.card J := by
  let L : Matrix α J ℝ := Matrix.of fun i j => (F i j : ℝ)
  let R : Matrix J α ℝ := Matrix.of fun j i => (G i j : ℝ)
  have bound := (rank_mul_le_left L R).trans (rank_le_card_width L)
  refine le_trans (noisy_identity (by decide : 2 ≤ 2) hq tiny (L*R) ?_)
    (Nat.mul_le_mul_left _ bound)
  intro u v
  have clear : ∃ z : ℤ, (∑ j, F u j * G v j) * 2^(h+h) = z := by
    choose z hz using fun j => ((hf u j).mul (hg v j)).2
    refine ⟨∑ j, z j,?_⟩
    rw [sum_mul,Int.cast_sum]
    exact sum_congr rfl fun j _ => hz j
  have near := grid_noise (by split <;> simp) clear (acc u v)
  simpa only [Rat.cast_sum,Rat.cast_mul,L,R,Matrix.mul_apply,Matrix.of_apply] using near

/-- The shared binary diagonal cannot be obtained from a singleton by
subexponentially many copies with linear coefficient height. -/
theorem bit_not_singleton :
    ¬ target (sites Bool) (fun _ => 1) ≤ supply (sites Bool) (fun _ => 0) 0 := by
  let t : Unit → ℕ := fun _ => 1
  let x : Unit → ℕ := fun _ => 0
  let T := target (sites Bool) t
  let Y := supply (sites Bool) x 0
  intro rel
  change Rel T.entries Y.entries at rel
  obtain ⟨K,hK⟩ := rel.2.2 2 (by decide) 3 (by decide)
  obtain ⟨n,test,hn⟩ := (hK.and (eventually_ge_atTop (16*(2*K+2)))).exists
  obtain ⟨J,_,f,copies,bound,acc⟩ := test
  letI : Subsingleton (Fin (2^0) × Fin (2^x ())) := by simp [x]; infer_instance
  letI : ∀ i, Subsingleton (Y.axis i) := fun i => (supplyEquiv x 0 i).subsingleton
  obtain ⟨y,hy⟩ := supply_unit (sites Bool) x 0
  let w : Key (Axis Y.axis n) := fun i _ => y i
  have unit : power Y.entries n w = 1 := prod_eq_one fun _ _ => hy
  let α := Fin n → Fin 2
  let F : α → J → ℚ := fun u j => f true j (read t n true u) (w true)
  let G : α → J → ℚ := fun v j => f false j (read t n false v) (w false)
  have exact_run (u v : α) :
      run f (power Y.entries n) (fun i => if i = true then read t n i u else read t n i v) =
        ∑ j, F u j * G v j := by
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_subsingleton _ w,unit,mul_one,Fintype.prod_bool]
    rfl
  have near (u v : α) : Close (3*n) (if u = v then 1 else 0) (∑ j, F u j * G v j) := by
    rw [← exact_run, ← entry true t n u v]
    exact acc _
  have dim : Fintype.card α = 2^n := by simp [α,Fintype.card_fun]
  have tiny : 4*Fintype.card α ≤ 2^(3*n) := by
    rw [dim,show 4 = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have size := factor_bound (h := K*n) (by omega : 0 < 3*n) tiny F G
    (fun u j => bound _ _ _ _) (fun v j => bound _ _ _ _) near
  rw [dim,← two_mul,← mul_assoc] at size
  exact grid_forces hn (by omega) size copies

/-- A legal family of tests in the abstract interface, lacking any
spectral completeness. -/
def emptySpectrum : Spectrum (sites Bool) ℝ where
  Point := Empty
  eval f := f.elim
  select f := f.elim
  value f := f.elim
  on_bit f := f.elim
  one_le f := f.elim
  nontrivial f := f.elim
  on_sum f := f.elim

theorem empty_fails : ¬ DiagonalLift emptySpectrum false 2 := by
  intro lift
  apply bit_not_singleton
  refine lift (fun _ => 1) (fun _ => 0) 0 id (fun _ => 0)
    (fun m u => (power (target (sites Bool) (fun _ => 1)).entries m u : ℝ))
    tendsto_id (fun _ => rfl) (by simp) ?_ ?_
  · exact Eventually.of_forall fun _ f => Empty.elim f
  · intro q
    exact Eventually.of_forall fun m u => by simp [Noise]

#print axioms bit_not_singleton
#print axioms emptySpectrum
#print axioms empty_fails
end ATG.Lift.Pair
