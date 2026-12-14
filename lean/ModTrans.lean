import ModCompose
import ModAccuracy
import ModExact

/-! Transitivity for actual coordinate witnesses. The inner accuracy rate
depends on the outer height constant, chosen before the inner comparison. -/
namespace ATG.ModOrder
open Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C : ι → Type}
    [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    {X : Tensor A} {Y : Tensor B} {Z : Tensor C}

def reserve (B : ι → Type) [∀ i, Fintype (B i)] (K c : ℕ) : ℕ :=
  Fintype.card ι * K + ((∑ i, Fintype.card (B i)) + (1 + (c+1)))

theorem Test.combine {r c K M n : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (outer : Test X Y (2*r) (c+1) K n)
    (inner : Test Y Z (2*r) (reserve B K c) M n) :
    Test X Z r c (K+M+(∑ i, Fintype.card (B i))) n := by
  obtain ⟨J, _, f, hj, hf, hxy⟩ := outer
  obtain ⟨L, _, g, hl, hg, hyz⟩ := inner
  refine ⟨J × L, inferInstance, compose f g, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact combine_counts hj hl
  · rw [add_mul, add_mul]
    exact hf.compose_maps hg (axis_size B n)
  · rw [run_compose]
    have hJ : Fintype.card J ≤ 2^n := (Nat.le_self_pow (by positivity : 2*r ≠ 0) _).trans hj
    refine Accuracy.trans (hxy.mono (by rw [add_mul, one_mul]; omega))
      (Accuracy.run_map hf hJ (key_size B n) (hyz.mono ?_))
    simp only [reserve, add_mul, one_mul, mul_assoc]
    omega

theorem Rel.trans (xy : Rel X Y) (yz : Rel Y Z) : Rel X Z := by
  refine ⟨xy.1, yz.2.1, ?_⟩
  intro r hr c _hc
  obtain ⟨K, hk⟩ := xy.2.2 (2*r) (by positivity) (c+1) (by positivity)
  obtain ⟨M, hm⟩ := yz.2.2 (2*r) (by positivity) (reserve B K c) (by unfold reserve; omega)
  refine ⟨K+M+(∑ i, Fintype.card (B i)), ?_⟩
  filter_upwards [hk,hm,eventually_ge_atTop 1] with n h₁ h₂ hn
  exact Test.combine hr hn h₁ h₂

/-- Bundled based dyadic tensors with arbitrary local dimensions. -/
structure Based (ι : Type) where
  axis : ι → Type
  [finite : ∀ i, Fintype (axis i)]
  entries : Tensor axis
  dyadic : Dyadic entries

attribute [instance] Based.finite

instance : Preorder (Based ι) where
  le U V := Rel U.entries V.entries
  le_refl U := Rel.refl U.dyadic
  le_trans _ _ _ := Rel.trans

#print axioms Test.combine
#print axioms Rel.trans
#print axioms instPreorderBased
end ATG.ModOrder
