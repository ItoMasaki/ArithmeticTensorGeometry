import SliceCount
import GeoWords

/-! A different singleton cut may be chosen for each word. Restrict the
two factors separately, then group their products by the chosen site. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Geo ATG.Precision Finset
open scoped Classical

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}

private theorem group_slices {D : Type} [Fintype D] {X : Tensor A} (p : D → ι)
    (F : (d : D) → A (p d) → ℚ) (G : D → Key A → ℚ)
    (hg : ∀ d x c, G d (Function.update x (p d) c) = G d x)
    (eq : ∀ x, X x = ∑ d, F d (x (p d)) * G d x) :
    Fintype.card D ∈ counts X := by
  refine ⟨fun i => {d // p d = i},fun _ => inferInstance,?_,?_⟩
  · refine ⟨fun _ d a => F d.val (d.property.symm ▸ a),fun _ d => G d.val,?_,?_⟩
    · rintro _ ⟨d,rfl⟩ x c
      exact hg d x c
    · intro x
      rw [eq,← Fintype.sum_fiberwise p (fun d => F d (x (p d)) * G d x)]
      refine sum_congr rfl fun i _ => sum_congr rfl ?_
      rintro ⟨d,rfl⟩ _
      rfl
  · simpa using Fintype.sum_fiberwise p (fun _ => (1 : ℕ))

private theorem split_block {J β : Type} [Fintype J] [Fintype β]
    {B : ι → Type} [∀ i, Fintype (B i)] {Y : Tensor B} {i : ι}
    (W : Blocks {i} Y β) (f : Maps A B J) :
    ∃ (F : J × β → A i → ℚ) (G : J × β → Key A → ℚ),
      (∀ d x c, G d (Function.update x i c) = G d x) ∧
      ∀ x, run f Y x = ∑ d, F d (x i) * G d x := by
  cases isEmpty_or_nonempty (Key B) with
  | inl h => exact ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ _ => rfl,fun _ => by simp [run]⟩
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
    refine ⟨F,G,?_,?_⟩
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

theorem supply_count {ι I J : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype I] [Fintype J] {A : ι → Type} (S : I → Finset ι) (x : I → ℕ) (k n : ℕ)
    (p : (Fin n → I) → ι) (proper : ∀ w, Cross {p w} univ)
    (f : Maps A (Axis (supply S x k).axis n) J) :
    Fintype.card J * (∑ w : Fin n → I, ∏ j,
      (2^k * 2^(if Cross {p w} (S (w j)) then x (w j) else 0))) ∈
      counts (run f (power (supply S x k).entries n)) := by
  obtain ⟨Y,β,inst,dec,card,blocks⟩ := supply_words S x k n (fun w => {p w}) proper
  choose F G hg eq using fun w => split_block (Classical.choice (blocks w)) f
  let D := Σ w, J × β w
  have size : Fintype.card D = Fintype.card J * (∑ w : Fin n → I, ∏ j,
      (2^k * 2^(if Cross {p w} (S (w j)) then x (w j) else 0))) := by
    rw [Fintype.card_sigma,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [Fintype.card_prod,card]
  rw [← size]
  refine group_slices (fun d : D => p d.1) (fun d => F d.1 d.2)
    (fun d => G d.1 d.2) (fun d => hg d.1 d.2) ?_
  intro a
  rw [Fintype.sum_sigma]
  simp_rw [← eq]
  simp only [run,dec,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

#print axioms supply_count
end ATG.Slices
