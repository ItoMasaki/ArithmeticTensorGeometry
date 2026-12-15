import SliceCount
import GeoWords

/-! A different singleton cut may be chosen for each word. Restrict the
two factors separately, then group their products by the chosen site. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Geo ATG.Precision Finset
open scoped Classical

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}

private theorem split_block {J β : Type} [Fintype J] [Fintype β]
    {B : ι → Type} [∀ i, Fintype (B i)] {Y : Tensor B} {i : ι}
    (W : Blocks {i} Y β) (f : Maps A B J) :
    ∃ (F : J × β → A i → ℚ) (G : J × β → Key A → ℚ),
      (∀ K b : ℕ, Bounded K f → Fintype.card (B i) ≤ 2^b → ∀ d a, Height (K+b) (F d a)) ∧
      (∀ d x c, G d (Function.update x i c) = G d x) ∧
      ∀ x, run f Y x = ∑ d, F d (x i) * G d x := by
  cases isEmpty_or_nonempty (Key B) with
  | inl h =>
    exact ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ _ _ _ _ => Height.zero _,
      fun _ _ _ => rfl,fun _ => by simp [run]⟩
  | inr h =>
    obtain ⟨b⟩ := h
    let Z := (j : {j // j ≠ i}) → B j
    let y (a : B i) (z : Z) := (Equiv.piSplitAt i B).symm (a,z)
    let u (a : B i) := y a (fun j => b j)
    let v (z : Z) := y (b i) z
    have split (a : B i) (z : Z) : y a z = mix {i} (u a) (v z) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [mix,u,y,Equiv.piSplitAt]
      · simp [mix,hj,v,y,Equiv.piSplitAt]
    let P (j : J) (x : Key A) (z : Z) :=
      ∏ l ∈ univ.erase i, f l j (x l) (v z l)
    let F (d : J × β) (a : A i) := ∑ t, f i d.1 a t * W.left (u t) d.2
    let G (d : J × β) (x : Key A) := ∑ z, P d.1 x z * W.right (v z) d.2
    refine ⟨F,G,?_,?_,?_⟩
    · intro K m bound size d a
      exact Height.sum size fun t => (bound i d.1 a t).mul (W.hl (u t) d.2)
    · intro d x c
      refine sum_congr rfl fun z _ => congrArg (· * W.right (v z) d.2) ?_
      refine prod_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (mem_erase.mp hl).1]
    · intro x
      rw [run,Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp (Equiv.piSplitAt i B).symm,Fintype.sum_prod_type]
      dsimp only [F,G]
      simp_rw [sum_mul,mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      have prod : (∏ l, f l j (x l) (y a z l)) = f i j (x i) a * P j x z := by
        rw [← mul_prod_erase _ _ (mem_univ i)]
        refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun l hl => ?_)
        · simp [y,Equiv.piSplitAt]
        · simp [v,y,Equiv.piSplitAt,(mem_erase.mp hl).1]
      change (∏ l, f l j (x l) (y a z l)) * Y (y a z) = _
      rw [prod,split,W.entry,mul_sum]
      refine sum_congr rfl fun d _ => ?_
      ring

end

/-- Keep the count by direction by testing against arbitrary weights.
Only the one-site factor needs a height bound. Its extra cost is the
bit size of the source axis at that site. -/
theorem supply_factors {ι I J : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype I] [Fintype J] {A : ι → Type} (S : I → Finset ι) (x : I → ℕ) (k n : ℕ)
    (p : (Fin n → I) → ι) (proper : ∀ w, Cross {p w} univ)
    (f : Maps A (Axis (supply S x k).axis n) J) :
    ∃ (L : ι → Type) (_ : ∀ i, Fintype (L i))
      (F : (i : ι) → L i → A i → ℚ) (G : (i : ι) → L i → Key A → ℚ),
      (∀ (K : ℕ) (b : ι → ℕ), Bounded K f →
        (∀ i, Fintype.card (Axis (supply S x k).axis n i) ≤ 2^(b i)) →
        ∀ i j a, Height (K+b i) (F i j a)) ∧
      (∀ i j a c, G i j (Function.update a i c) = G i j a) ∧
      (∀ a, run f (power (supply S x k).entries n) a = ∑ i, ∑ j, F i j (a i) * G i j a) ∧
      ∀ {R : Type} [CommSemiring R] (c : ι → R),
        (∑ i, c i * (Fintype.card (L i) : R)) =
          (Fintype.card J : R) * ∑ w : Fin n → I, c (p w) *
            (↑(∏ j, (2^k * 2^(if Cross {p w} (S (w j)) then x (w j) else 0)) : ℕ) : R) := by
  obtain ⟨Y,β,inst,dec,card,blocks⟩ := supply_words S x k n (fun w => {p w}) proper
  choose F G hf hg eq using fun w => split_block (Classical.choice (blocks w)) f
  let D := Σ w, J × β w
  let L := fun i => {d : D // p d.1 = i}
  refine ⟨L,fun _ => inferInstance,fun _ d a => F d.val.1 d.val.2 (d.property.symm ▸ a),
    fun _ d => G d.val.1 d.val.2,?_,?_,?_,?_⟩
  · rintro K b bound size _ ⟨d,rfl⟩ a
    exact hf d.1 K _ bound (size _) d.2 a
  · rintro _ ⟨d,rfl⟩ a c
    exact hg d.1 d.2 a c
  · intro a
    calc
      _ = ∑ d : D, F d.1 d.2 (a (p d.1)) * G d.1 d.2 a := by
        rw [Fintype.sum_sigma]
        simp_rw [← eq]
        simp only [run,dec,mul_sum]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_comm
      _ = _ := by
        rw [← Fintype.sum_fiberwise (fun d : D => p d.1)
          (fun d => F d.1 d.2 (a (p d.1)) * G d.1 d.2 a)]
        refine sum_congr rfl fun i _ => sum_congr rfl ?_
        rintro ⟨d,rfl⟩ _
        rfl
  · intro R _ c
    calc
      _ = ∑ d : D, c (p d.1) := by
        rw [← Fintype.sum_fiberwise (fun d : D => p d.1) (fun d => c (p d.1))]
        refine sum_congr rfl fun i _ => ?_
        calc
          _ = ∑ _ : L i, c i := by simp [mul_comm]
          _ = _ := sum_congr rfl fun d _ => congrArg c d.property.symm
      _ = _ := by
        rw [Fintype.sum_sigma,mul_sum]
        refine sum_congr rfl fun w _ => ?_
        simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,card,Nat.cast_mul]
        ac_rfl

theorem supply_bounded {ι I J : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype I] [Fintype J] {A : ι → Type} (S : I → Finset ι) (x : I → ℕ) (k n : ℕ)
    (p : (Fin n → I) → ι) (proper : ∀ w, Cross {p w} univ)
    (f : Maps A (Axis (supply S x k).axis n) J) {K b : ℕ} (bound : Bounded K f)
    (size : ∀ i, Fintype.card (Axis (supply S x k).axis n i) ≤ 2^b) :
    ∃ (L : ι → Type) (_ : ∀ i, Fintype (L i))
      (F : (i : ι) → L i → A i → ℚ) (G : (i : ι) → L i → Key A → ℚ),
      (∀ i j a, Height (K+b) (F i j a)) ∧
      (∀ i j a c, G i j (Function.update a i c) = G i j a) ∧
      (∀ a, run f (power (supply S x k).entries n) a = ∑ i, ∑ j, F i j (a i) * G i j a) ∧
      (∑ i, Fintype.card (L i)) = Fintype.card J * (∑ w : Fin n → I, ∏ j,
        (2^k * 2^(if Cross {p w} (S (w j)) then x (w j) else 0))) := by
  obtain ⟨L,inst,F,G,hf,hg,eq,card⟩ := supply_factors S x k n p proper f
  refine ⟨L,inst,F,G,hf K (fun _ => b) bound size,hg,eq,?_⟩
  simpa only [one_mul,Nat.cast_id] using card (fun _ => (1 : ℕ))

theorem supply_count {ι I J : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype I] [Fintype J] {A : ι → Type} (S : I → Finset ι) (x : I → ℕ) (k n : ℕ)
    (p : (Fin n → I) → ι) (proper : ∀ w, Cross {p w} univ)
    (f : Maps A (Axis (supply S x k).axis n) J) :
    Fintype.card J * (∑ w : Fin n → I, ∏ j,
      (2^k * 2^(if Cross {p w} (S (w j)) then x (w j) else 0))) ∈
      counts (run f (power (supply S x k).entries n)) := by
  obtain ⟨L,inst,F,G,_,hg,eq,card⟩ := supply_factors S x k n p proper f
  refine ⟨L,inst,⟨F,G,hg,eq⟩,?_⟩
  simpa only [one_mul,Nat.cast_id] using card (fun _ => (1 : ℕ))

#print axioms supply_factors
#print axioms supply_bounded
#print axioms supply_count
end ATG.Slices
