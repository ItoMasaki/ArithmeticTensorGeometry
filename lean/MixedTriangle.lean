import MixedLabels
import MixedSize
import SmallTriangle
import SliceWords
import SliceWordChoice

/-! A finite triangle comparison including both errors. The precision
threshold depends only on the demand power. The height cost of each
slice uses just the one separated supply axis. -/
namespace ATG.Slices
open ATG.ModOrder ATG.Precision ATG.Geo.TriangleGap Finset
open scoped Classical

variable {m n q h K : ℕ}

/-- Each site reads two three-bit labels. There are 2^(18m) keys. -/
theorem triangle_precision (tiny : 18*m < q) :
    (∏ i, siteDim edges (fun _ => 2^3) i ^ m) < 2^q := by
  simp only [triangle_dim,prod_const,card_univ,Fintype.card_fin]
  rw [show 64 = (2:ℕ)^6 by decide,← pow_mul,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- Mixed directions, one common height budget, no coefficient
restriction on the factors involving the other two sites. -/
theorem triangle_mixed_slices {L : Fin 3 → Type} [∀ i, Fintype (L i)]
    {Y : Tensor (Axis (target edges (fun _ => 3)).axis m)}
    (dec : BoundedSlices Y L (fun _ => h))
    (acc : Accuracy q (power (target edges (fun _ => 3)).entries m) Y)
    (tiny : 18*m < q) :
    64^m ≤ (∑ i, Fintype.card (L i)) * (2*h + 6*m + 1) := by
  have lower := labels_mixed_lower edges (fun _ => 2^3) (fun _ => by norm_num)
    m dec acc (triangle_precision tiny)
  simp only [triangle_dim] at lower
  by_contra! few
  exact (not_lt_of_ge lower) (triangle_loss _ h m few)

/-- For arbitrary powers m and n, a successful map with copy set J
must bridge the gap between the demand rate 64 and supply rate 48. -/
theorem triangle_mixed_cost {J : Type} [Fintype J]
    (f : Maps (Axis (target edges (fun _ => 3)).axis m)
      (Axis (supply edges (fun _ => 6) 0).axis n) J)
    (bound : Bounded K f)
    (acc : Accuracy q (power (target edges (fun _ => 3)).entries m)
      (run f (power (supply edges (fun _ => 6) 0).entries n)))
    (tiny : 18*m < q) :
    64^m ≤ (2*(K+8*n) + 6*m + 1) * (Fintype.card J * 48^n) := by
  obtain ⟨p,proper,cost⟩ := triangle_choice n
  obtain ⟨L,inst,F,G,hF,hG,eq,count⟩ :=
    supply_bounded edges (fun _ => 6) 0 n p proper f bound (triangle_axis_size n)
  have lower := triangle_mixed_slices (L := L) (h := K+8*n) ⟨F,G,hF,hG,eq⟩ acc tiny
  rw [count,Nat.mul_comm _ (2*(K+8*n) + 6*m + 1)] at lower
  exact lower.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cost))

#print axioms triangle_precision
#print axioms triangle_mixed_slices
#print axioms triangle_mixed_cost
end ATG.Slices
