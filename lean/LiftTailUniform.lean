import LiftTailRows
import LiftBudgetSource

/-! A logarithmic bound on depth suffices to specify the noise
rate in advance. Only the internal rounding width depends on the maps. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift ATG.Radix Finset Filter

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike K]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {Y : Tensor B} {D : ℕ}

theorem bounded_rows (hd : 2 ≤ D) (even : 2 ∣ D) (unit : ∃ y, Y y = 1)
    (integral : ∀ z, ∃ y : ℤ, Y z = y)
    (X : Key A → ℝ) (comparison : ConstantCopies Y (fun x => (X x : K)))
    (H₀ a G e J : ℕ) (ha : 4*(H₀+1) ≤ D^a)
    (card : Fintype.card (Key B) ≤ D^e) (supply : ∀ z, |(Y z : ℝ)| ≤ (D : ℝ)^J) :
    ∃ l k : ℕ, ∀ C g : ℕ, 2+2*g ≤ D^G → ∃ F : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (N : Key A → ℝ) (Z T : Key A → ℤ)
      (r h M cut q : ℕ),
      (∀ x, (Z x : ℝ) = X x + N x) →
      (∀ x, ∃ z : ℤ, (D : ℝ)^h * X x = z) →
      (∀ x, |N x| ≤ ((D : ℝ)^q)⁻¹) →
      0 < q → M ≤ H₀*b → b ≤ g*r → h*(r-1) ≤ H₀*b → (H₀+H₀+2+(1+e+J)+(C+a+(G+1)))*b ≤ q*(cut+1) →
      let S := control ι D M h r cut (k*(b+1)) (F*b)
      let paths := S.histories (Fin b) q g
      ∃ v : Out A b → Values (Fin b) (ι → Fin (F*b)),
        let term := fun a x => S.replayTerm hd (v x) (atKey (fun _ => N) x)
          (atInt (fun _ => Z) x) (atInt (fun _ => T) x) a
        (∀ a ∈ paths, Rep (power Y b) (term a)
          (copies (Fintype.card (Key A)) b l g cut M q)
          (height D b (Fintype.card ι*k) M)) ∧
        ∀ x : Out A b, ∃ z : ℤ,
          |powK (fun u => (Z u : ℝ) + (D : ℝ)^q * T u) b x -
            ((2 : ℝ)^M * z + (paths.map (fun a => term a x)).sum)| ≤ ((D : ℝ)^(C*b))⁻¹ := by
  choose y hy using integral
  let R := univ.sup (fun z => (y z).natAbs)
  have bound (z : Key B) : |y z| ≤ R := by
    have le : (y z).natAbs ≤ R := le_sup (f := fun i => (y i).natAbs) (mem_univ z)
    simpa using (Int.ofNat_le.mpr le)
  obtain ⟨l,k,powers⟩ := from_copies hd X comparison y hy bound
  let n := Fintype.card ι
  refine ⟨l+n,k,fun C g hg => ?_⟩
  obtain ⟨L,amp⟩ := amplitude B hd l k R n g H₀
  refine ⟨L+(C+a+(G+1)),?_⟩
  filter_upwards [tail_rows (A := A) hd even unit L C g a H₀ G e J ha hg card supply,
    eventually_ge_atTop 1, eventually_ge_atTop ((l+n+D*n)*(g+1))] with b plan hb over
  intro N Z T r h M cut q split grid small hq hm fuel hr pay S paths
  obtain ⟨hw,hx,blocks⟩ := powers b
  exact plan (fun _ => X) (fun _ => N)
    (fun _ => Z) (fun _ => T) r h M cut (k*(b+1)) (weight B (2^(l+b)) R b) q (l+n) k
    over
    (fun _ => split) (fun _ => grid) (fun _ => small) hq hm fuel hr hw hx blocks
    (amp b M hb hm) pay

#print axioms bounded_rows
end ATG.Shared.Budgeted
