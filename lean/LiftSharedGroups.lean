import LiftSharedError

noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Lift ATG.Radix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : ι → Type}
    [∀ i, Fintype (B i)] {D H W m b : ℕ}

def signedGroup (a : Fin b → Key A → ℝ) (t q : Finset (Fin b)) (x : Out A b) :=
  (∏ i ∈ t, -atKey a x i) * ∏ i ∈ q, atKey a x i

/-- Rules is defined for all pairs. Overlapping pairs are unreachable.
Provide their scalar entries without asking for any maps on those pairs. -/
theorem unused (hd : 2 ≤ D) (hw : 1 ≤ W) (m : ℕ) (z : ℝ) (hz : |z| ≤ (D : ℝ)^H) :
    ∃ v, PlaneOK ι D H W m z v := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let f := fun i => if i = i₀ then z else (1 : ℝ)
  have bound (i : ι) : |f i| ≤ (D : ℝ)^H := by
    unfold f
    split
    · exact hz
    rw [abs_one]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega))
  obtain ⟨a,_,ok⟩ := buildGroups (ι := ι) (J := Unit) hd m f bound W
  let w := fun _ : Unit => (1 : ℤ)
  let idx := fun (_ : Unit) (i : ι) => i
  have eq : contract w idx f = z := by simp [contract,w,idx,f]
  have cert : PlaneOK ι D H W m (contract w idx f) (plane w idx a) :=
    ok w idx (by simp [w]; exact_mod_cast hw)
  rw [eq] at cert
  exact ⟨_,cert⟩

theorem prepare {Y : Tensor B} (hd : 2 ≤ D) (hw : 1 ≤ W) (m : ℕ)
    (a : Fin b → Key A → ℝ)
    (bound : ∀ t q x, |signedGroup a t q x| ≤ (D : ℝ)^H)
    (blocks : ∀ t q, Disjoint t q → ExactBlock Y (t ∪ q) (signedGroup a t q) D H W) :
    ∃ v : Out A b → Values (Fin b) (ι → Fin m),
      (∀ x t q, PlaneOK ι D H W m (signedGroup a t q x) (v x t q)) ∧
      ∀ t q, Disjoint t q → ∀ p, OnBlock Y (t ∪ q) (fun x => (v x t q p : ℝ)) := by
  have pair (t q : Finset (Fin b)) :
      ∃ v : Out A b → (ι → Fin m) → ℤ,
        (∀ x, PlaneOK ι D H W m (signedGroup a t q x) (v x)) ∧
        (Disjoint t q → ∀ p, OnBlock Y (t ∪ q) (fun x => (v x p : ℝ))) := by
    by_cases dis : Disjoint t q
    · obtain ⟨v,hv,rep⟩ := roundBlock hd m (blocks t q dis)
      exact ⟨v,hv,fun _ => rep⟩
    choose v hv using fun x => unused (ι := ι) hd hw m _ (bound t q x)
    exact ⟨v,hv,fun h => (dis h).elim⟩
  choose v hv rep using pair
  exact ⟨fun x t q => v t q x,fun x t q => hv t q x,rep⟩

#print axioms prepare
end ATG.Shared
