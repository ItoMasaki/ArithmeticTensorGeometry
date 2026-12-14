import ModPin

/-! Passing from powered comparison witnesses to the entire tail.
The longer power n+l is restricted at unit output coordinates. Supply
coordinates on the l remaining factors become extra direct-sum copies. -/
namespace ATG.ModOrder
open Filter

theorem pin_count {j a r n l d : ℕ} (hj : j^(4*r) ≤ 2^(n+l))
    (ha : a ≤ 2^(d*l)) (hlen : l ≤ n) (hroom : d*l*(2*r) ≤ n) :
    (j*a)^r ≤ 2^n := by
  apply combine_counts
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, show 2*r*2 = 4*r by omega]
    exact hj.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · refine (Nat.pow_le_pow_left ha _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hroom

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type}
  [∀ i, Fintype (B i)] {X : Tensor A} {Y : Tensor B}

/-- The stride may depend on the requested copy budget and precision. -/
def Batches (X : Tensor A) (Y : Tensor B) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ c : ℕ, 0 < c →
    ∃ p K : ℕ, 0 < p ∧ ∀ᶠ j in atTop, Test X Y r c K (p*j)

/-- All sufficiently large lengths admit power tests with an arbitrarily
small relative overshoot, with one height rate for that whole tail. -/
def Near (X : Tensor A) (Y : Tensor B) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ c : ℕ, 0 < c → ∀ d : ℕ,
    ∃ K : ℕ, ∀ᶠ n in atTop, ∃ l : ℕ, l ≤ n ∧ d*l ≤ n ∧ Test X Y r c K (n+l)

theorem Rel.batches (rel : Rel X Y) : Batches X Y := by
  intro r hr c hc
  obtain ⟨K, h⟩ := rel.2.2 r hr c hc
  exact ⟨1,K,by decide, by simpa only [one_mul] using h⟩

theorem Batches.near (bs : Batches X Y) : Near X Y := by
  intro r hr c hc d
  obtain ⟨p,K,hp,tests⟩ := bs r hr c hc
  obtain ⟨m,hm⟩ := eventually_atTop.1 tests
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop (m*p), eventually_ge_atTop (d*p),
    eventually_ge_atTop p] with n h₁ h₂ h₃
  have hn := Nat.lt_div_mul_add (a := n) hp
  have sub := Nat.div_mul_le_self n p
  have fit := hm (n/p+1) (Nat.le.step ((Nat.le_div_iff_mul_le hp).mpr h₁))
  rw [mul_add, mul_one, mul_comm p] at fit
  refine ⟨n/p*p+p-n, by omega, (Nat.mul_le_mul_left d (show n/p*p+p-n ≤ p by omega)).trans h₂, ?_⟩
  rwa [Nat.add_sub_of_le hn.le]

#print axioms pin_count
#print axioms Rel.batches
#print axioms Batches.near

theorem Near.rel [Nonempty ι] (tests : Near X Y)
    (dx : Dyadic X) (dy : Dyadic Y) (unit : ∃ x, X x = 1) : Rel X Y := by
  refine ⟨dx,dy,?_⟩
  obtain ⟨x₀,hx⟩ := unit
  obtain ⟨h,hy⟩ := dy
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro r hr c hc
  let d := ∑ i, Fintype.card (B i)
  obtain ⟨K,hK⟩ := tests (4*r) (by positivity) c hc (d*(2*r))
  refine ⟨K+K+h, ?_⟩
  filter_upwards [hK] with n hn
  obtain ⟨l,hlen,hroom,J,_,f,hj,hf,acc⟩ := hn
  obtain ⟨g,hg,hacc⟩ := pin_witness (n := n) (l := l) i₀ x₀ hx hy hf acc
  refine ⟨J × Key (Axis B l), inferInstance, g, ?_, ?_, hacc.mono (Nat.mul_le_mul_left _ (by omega))⟩
  · rw [Fintype.card_prod]
    apply pin_count hj (key_size B l) hlen
    rw [mul_right_comm d]
    exact hroom
  · intro i j x y
    apply (hg i j x y).mono
    rw [add_mul, add_mul, mul_add, mul_comm l h]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left K hlen) _)
      (Nat.mul_le_mul_left h hlen)

/-- To prove comparison it suffices to give witnesses at sufficiently large
multiples of a single positive length for each requested pair of rates. -/
theorem rel_iff_batches [Nonempty ι] (dx : Dyadic X) (dy : Dyadic Y)
    (unit : ∃ x, X x = 1) : Rel X Y ↔ Batches X Y :=
  ⟨Rel.batches, fun bs => bs.near.rel dx dy unit⟩

#print axioms Near.rel
#print axioms rel_iff_batches
end ATG.ModOrder
