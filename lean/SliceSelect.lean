import SliceBase
import SlicePin

/-! Selecting local coordinates preserves any prescribed slice counts.
Pinning and forgetting private readings give opposite selections, even
for tensor powers followed by an entrywise change of scalars. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [DecidableEq ι] {A B J : ι → Type} {R : Type} [Semiring R]

section Select
variable [Fintype ι] [∀ i, Fintype (J i)]

theorem HasSlices.select {X : Key A → R} (h : HasSlices X J) (e : ∀ i, B i → A i) :
    HasSlices (fun x : Key B => X (fun i => e i (x i))) J := by
  obtain ⟨f,g,hg,hX⟩ := h
  let lift (x : Key B) : Key A := fun i => e i (x i)
  refine ⟨fun i j b => f i j (e i b),fun i j x => g i j (lift x),?_,fun x => hX (lift x)⟩
  intro i j x c
  have upd : lift (Function.update x i c) = Function.update (lift x) i (e i c) := by
    funext s
    by_cases hs : s = i
    · subst s; simp [lift]
    · simp [lift,hs]
  exact (congrArg (g i j) upd).trans (hg i j (lift x) (e i c))

theorem HasSlices.select_power {X : Tensor A} {Y : Tensor B} {n : ℕ} {cast : ℚ → R}
    (h : HasSlices (fun x => cast (power X n x)) J)
    (e : ∀ i, B i → A i) (he : ∀ x, X (fun i => e i (x i)) = Y x) :
    HasSlices (fun x => cast (power Y n x)) J := by
  let lift (i : ι) (x : Axis B n i) : Axis A n i := fun j => e i (x j)
  have eq : (fun x : Key (Axis B n) => power X n (fun i => lift i (x i))) = power Y n := by
    funext x
    exact prod_congr rfl fun j _ => he (fun i => x i j)
  rw [← eq]
  exact h.select lift

end Select

variable [Fintype I] [DecidableEq I]

theorem forget_private (S : I → Finset ι) (d : I → ℕ) :
    ∃ e : (i : ι) → (labels S d).axis i → (labels (core S) d).axis i,
      ∀ x, (labels (core S) d).entries (fun i => e i (x i)) = (labels S d).entries x := by
  have sub (p : I) : core S p ⊆ S p := by unfold core; split <;> simp
  let e (i : ι) (u : Readings S d i) : Readings (core S) d i :=
    fun p h => u p (sub p h)
  refine ⟨e,fun x => ?_⟩
  have iff : Agree (core S) d (fun i => e i (x i)) ↔ Agree S d x := by
    constructor
    · intro h p i j hi hj
      by_cases he : i = j
      · subst j; rfl
      · have large : 2 ≤ (S p).card := one_lt_card.mpr ⟨i,hi,j,hj,he⟩
        exact h p i j (by rwa [core,if_pos large]) (by rwa [core,if_pos large])
    · exact fun h p i j hi hj => h p i j (sub p hi) (sub p hj)
  change (if Agree (core S) d _ then _ else _) = (if Agree S d x then _ else _)
  simp only [iff]

variable [Fintype ι]

theorem pin_power_map_iff (S : I → Finset ι) (d : I → ℕ) (hd : ∀ p, 0 < d p)
    (n : ℕ) (J : ι → Type) [∀ i, Fintype (J i)] (cast : ℚ → R) :
    HasSlices (fun x => cast (power (labels S d).entries n x)) J ↔
    HasSlices (fun x => cast (power (labels (core S) d).entries n x)) J := by
  obtain ⟨e,he⟩ := pin S d hd
  obtain ⟨f,hf⟩ := forget_private S d
  exact ⟨fun h => h.select_power e he,fun h => h.select_power f hf⟩

theorem pin_power_iff (S : I → Finset ι) (d : I → ℕ) (hd : ∀ p, 0 < d p)
    (n : ℕ) (J : ι → Type) [∀ i, Fintype (J i)] :
    HasSlices (power (labels S d).entries n) J ↔
    HasSlices (power (labels (core S) d).entries n) J :=
  pin_power_map_iff S d hd n J id

#print axioms HasSlices.select
#print axioms HasSlices.select_power
#print axioms forget_private
#print axioms pin_power_map_iff
#print axioms pin_power_iff
end ATG.Slices
