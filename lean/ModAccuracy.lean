import ModOrder

/-! Accuracy of a composed modular map. Multiplication loses one
coefficient budget on both error terms. Summing over input words and
copy labels requires extra precision on the absolute error only. -/
namespace ATG.ModOrder

variable {ι : Type} {A B : ι → Type} {J : Type}

theorem Accuracy.mono {P Q : Tensor A} {d e : ℕ}
    (h : Accuracy d P Q) (le : e ≤ d) : Accuracy e P Q := by
  intro x
  obtain ⟨g,l,hg,hl,eq⟩ := h x
  exact ⟨g,l,hg.mono le,hl.mono le,eq⟩

theorem Accuracy.trans {P Q R : Tensor A} {d : ℕ}
    (h1 : Accuracy (d+1) P Q) (h2 : Accuracy (d+1) Q R) : Accuracy d P R := by
  intro x
  obtain ⟨g,l,hg,hl,eq⟩ := h1 x
  obtain ⟨g',l',hg',hl',eq'⟩ := h2 x
  refine ⟨g+g',l+l',(hg.add hg').mono (by omega),hl.add hl',?_⟩
  rw [eq,eq']
  ring

private theorem close_scale {a b : ℕ} {u v z : ℚ}
    (hz : Height a z) (hu : Close (a+b) u v) : Close b (z*u) (z*v) := by
  obtain ⟨g,l,hg,hl,eq⟩ := hu
  exact ⟨z*g,z*l,hg.scale hz,hl.scale hz,by rw [eq,mul_add,mul_add]⟩

private theorem close_sum [Fintype J] {k d : ℕ} {u v : J → ℚ}
    (size : Fintype.card J ≤ 2^k) (h : ∀ j, Close (k+d) (u j) (v j)) :
    Close d (∑ j, u j) (∑ j, v j) := by
  choose g l hg hl eq using h
  refine ⟨∑ j, g j,∑ j, l j,(High.sum hg).mono (by omega),Low.sum size hl,?_⟩
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => eq i

theorem Accuracy.run_map [Fintype ι] [DecidableEq ι] [∀ i, Fintype (B i)] [Fintype J]
    {P Q : Tensor B} {a b h d : ℕ} {f : Maps A B J}
    (hf : Bounded h f) (sizeJ : Fintype.card J ≤ 2^a) (sizeB : Fintype.card (Key B) ≤ 2^b)
    (acc : Accuracy (Fintype.card ι*h + (b+(a+d))) P Q) :
    Accuracy d (run f P) (run f Q) := by
  intro x
  unfold run
  apply close_sum sizeJ
  intro j
  apply close_sum sizeB
  intro y
  exact close_scale (Height.prod fun i => hf i j (x i) (y i)) (acc y)

#print axioms Accuracy.mono
#print axioms Accuracy.trans
#print axioms Accuracy.run_map
end ATG.ModOrder
