import LiftSharedCut
import LiftSharedRouteMaps

/-! Common histories and local maps from an ordinary power comparison.
The depth g is fixed before the noise and precision rates are chosen. -/
noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Lift ATG.Radix Finset Filter

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike K]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {Y : Tensor B} {D : ℕ}

theorem common_histories (hd : 2 ≤ D) (even : 2 ∣ D) (unit : ∃ y, Y y = 1)
    (integral : ∀ z, ∃ y : ℤ, Y z = y)
    (X : Key A → ℝ) (copies : ConstantCopies Y (fun x => (X x : K)))
    (C g H₀ : ℕ) :
    ∃ k F β : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (N : Key A → ℝ) (Z T : Key A → ℤ)
      (r h M cut q : ℕ),
      (∀ x, (Z x : ℝ) = X x + N x) →
      (∀ x, ∃ z : ℤ, (D : ℝ)^h * X x = z) →
      (∀ x, |N x| ≤ ((D : ℝ)^q)⁻¹) →
      0 < q → M ≤ H₀*b → b ≤ g*r → h*(r-1) ≤ b → β*b ≤ q*(cut+1) →
      let S := control ι D M h r cut (k*(b+1)) (F*b)
      let paths := S.histories (Fin b) q g
      ∃ (v : Out A b → Values (Fin b) (ι → Fin (F*b)))
        (J : Type) (_ : Fintype J) (maps : Local ℝ (Axis A b) (Axis B b) J),
        let term := fun a x => S.replayTerm hd (v x) (atKey (fun _ => N) x)
          (atInt (fun _ => Z) x) (atInt (fun _ => T) x) a
        (∀ a ∈ paths, ∃ m H, Rep (power Y b) (term a) m H) ∧
        (∀ x, runK maps (power Y b) x = (paths.map (fun a => term a x)).sum) ∧
        ∀ x : Out A b, ∃ z : ℤ,
          |powK (fun u => (Z u : ℝ) + (D : ℝ)^q * T u) b x -
            ((2 : ℝ)^M * z + runK maps (power Y b) x)| ≤ ((D : ℝ)^(C*b))⁻¹ := by
  choose y hy using integral
  let R := univ.sup (fun z => (y z).natAbs)
  have bound (z : Key B) : |y z| ≤ R := by
    have le : (y z).natAbs ≤ R := le_sup (f := fun i => (y i).natAbs) (mem_univ z)
    simpa using (Int.ofNat_le.mpr le)
  obtain ⟨l,k,powers⟩ := from_copies hd X copies y hy bound
  let n := Fintype.card ι
  obtain ⟨L,amp⟩ := amplitude B hd l k R n g H₀
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (4*(H₀+1)) (show 1 < D by omega)
  obtain ⟨β,discard⟩ := discardRate B hd l R n g H₀ (C+a+3*(g+1))
  refine ⟨k,L+(C+a)+3*(g+1),β,?_⟩
  filter_upwards [simultaneous (A := A) hd even unit L C g a H₀ ha.le,
    eventually_ge_atTop 1] with b plan hb
  intro N Z T r h M cut q split grid small hq hm fuel hr pay S paths
  obtain ⟨hw,hx,blocks⟩ := powers b
  have one : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have pos := lt_of_lt_of_le zero_lt_one one
  obtain ⟨v,J,inst,maps,planes,eq,err⟩ := plan (fun _ => X) (fun _ => N)
    (fun _ => Z) (fun _ => T) r h M cut (k*(b+1)) (weight B (2^(l+b)) R b) q
    (((D : ℝ)^q)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ one))
    (fun _ => split) (fun _ => grid) (fun _ => small) hq hm fuel hw hx blocks
    (amp b M hb hm) (discard b M h r q cut hb hm hr pay)
  refine ⟨v,J,inst,maps,?_⟩
  intro term
  refine ⟨history_maps unit S v (fun _ => N) planes hd q g (fun _ => Z) (fun _ => T),
    fun x => ?_,err⟩
  exact (eq x).trans (S.replay_all hd q g (v x) (atKey (fun _ => N) x)
    (atInt (fun _ => Z) x) (atInt (fun _ => T) x)).symm

#print axioms common_histories
end ATG.Shared
