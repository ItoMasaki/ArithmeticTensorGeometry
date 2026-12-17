import GeoGaussData

/-! Pairing the two vertex contributions on each edge gives its length
times the exterior angle in turns. The angles use only scalar Gram data
after orthogonal projection off that edge. -/
noncomputable section
namespace ATG.Geo
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem reject_swap (a b c : E) :
    reject (b-a) (b-c) = reject (a-b) (a-c) := by
  by_cases h : a = b
  · rw [h]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [show b-a = -(a-b) by abel,show b-c = a-c-(a-b) by abel,reject,reject,
    inner_neg_right,inner_sub_left,real_inner_self_eq_norm_sq,norm_neg,neg_div,neg_smul,
    smul_neg,neg_neg,sub_div,div_self (pow_ne_zero 2 hn),sub_smul,one_smul]
  abel

theorem directed_pair (a b c d : E) :
    directed a b c d + directed b a c d = ‖a-b‖ * edgeFraction a b c d := by
  by_cases h : a = b
  · simp [h,directed]
  have swap : edgeFraction b a c d = edgeFraction a b c d := by
    rw [edgeFraction,edgeFraction,reject_swap a b c,reject_swap a b d]
  rw [directed,directed,swap,← add_mul,show b-a = -(a-b) by abel,norm_neg,
    inner_neg_right,← add_div,← sub_eq_add_neg,← inner_sub_left,real_inner_self_eq_norm_sq,
    sq,mul_div_cancel_right₀]
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)

def edgeAngle (D : Fin 4 → Fin 4 → ℝ) (i j k l : Fin 4) : ℝ :=
  let L := D i j ^ 2
  let U := (D i k ^ 2 + L - D k j ^ 2) / 2
  let V := (D i l ^ 2 + L - D l j ^ 2) / 2
  let W := (D i k ^ 2 + D i l ^ 2 - D k l ^ 2) / 2
  Real.arccos (-(W - U * V / L) /
    (Real.sqrt (D i k ^ 2 - U ^ 2 / L) * Real.sqrt (D i l ^ 2 - V ^ 2 / L)))

def edgeWidth (D : Fin 4 → Fin 4 → ℝ) : ℝ :=
  let term := fun i j k l => D i j * (edgeAngle D i j k l / (2 * Real.pi))
  term 0 1 2 3 + term 0 2 1 3 + term 0 3 1 2 +
    term 1 2 0 3 + term 1 3 0 2 + term 2 3 0 1

private theorem reject_inner (e u v : E) : ⟪reject e u,reject e v⟫_ℝ =
    ⟪u,v⟫_ℝ - ⟪u,e⟫_ℝ * ⟪v,e⟫_ℝ / ‖e‖^2 := by
  by_cases h : e = 0
  · simp [h,reject]
  have hn := norm_ne_zero_iff.mpr h
  simp only [reject,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm e v]
  field_simp

private theorem reject_norm (e u : E) :
    ‖reject e u‖ = Real.sqrt (‖u‖^2 - ⟪u,e⟫_ℝ^2 / ‖e‖^2) := by
  rw [sq ⟪u,e⟫_ℝ,← real_inner_self_eq_norm_sq u,← reject_inner,real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private theorem polar_sub (a b c : E) :
    ⟪a-b,a-c⟫_ℝ = (‖a-b‖^2 + ‖a-c‖^2 - ‖b-c‖^2) / 2 := by
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,real_inner_comm]
  ring

theorem edgeFraction_dist (p : Fin 4 → E) (i j k l : Fin 4) :
    edgeFraction (p i) (p j) (p k) (p l) =
      edgeAngle (fun a b => dist (p a) (p b)) i j k l / (2 * Real.pi) := by
  simp only [edgeFraction,wedgeFraction,reject_inner,reject_norm,polar_sub,edgeAngle,dist_eq_norm]

theorem vertex_sum_eq_edges (p : Fin 4 → E) :
    vertexTerm (p 0) (p 1) (p 2) (p 3) + vertexTerm (p 1) (p 0) (p 2) (p 3) +
    vertexTerm (p 2) (p 0) (p 1) (p 3) + vertexTerm (p 3) (p 0) (p 1) (p 2) =
      edgeWidth (fun i j => dist (p i) (p j)) := by
  unfold edgeWidth
  simp only [← edgeFraction_dist p]
  simp only [dist_eq_norm,← directed_pair,vertexTerm]
  abel

/-- The case for the six-edge expression includes planar data with no
collinear triple. When one triangle collapses its middle site is redundant. -/
def strictTriples (D : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → D i j < D i k + D k j

private theorem height_identity (a b c : E) :
    4 * ‖a-b‖^2 * ‖reject (a-b) (a-c)‖^2 =
      (dist a b + dist a c + dist b c) * (dist a b + dist a c - dist b c) *
      (dist a b + dist b c - dist a c) * (dist a c + dist b c - dist a b) := by
  by_cases h : a = b
  · simp [h]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [← real_inner_self_eq_norm_sq (reject _ _),reject_inner,real_inner_self_eq_norm_sq,
    real_inner_comm (a-b) (a-c),polar_sub]
  simp only [dist_eq_norm]
  field_simp
  ring

theorem edge_height_iff (a b c : E) :
    a-b ≠ 0 ∧ reject (a-b) (a-c) ≠ 0 ↔
    dist b c < dist b a + dist a c ∧ dist a c < dist a b + dist b c ∧
    dist a b < dist a c + dist c b := by
  have h : a-b ≠ 0 ∧ reject (a-b) (a-c) ≠ 0 ↔
      4 * ‖a-b‖^2 * ‖reject (a-b) (a-c)‖^2 ≠ 0 := by
    simp [mul_ne_zero_iff]
  rw [h,height_identity,dist_comm b a,dist_comm c b]
  simp only [mul_ne_zero_iff,sub_ne_zero]
  constructor
  · rintro ⟨⟨⟨_,bc⟩,ac⟩,ab⟩
    have u := dist_triangle b a c
    have v := dist_triangle a c b
    rw [dist_comm b a] at u
    rw [dist_comm c b] at v
    exact ⟨lt_of_le_of_ne u bc.symm,lt_of_le_of_ne (dist_triangle _ _ _) ac.symm,
      lt_of_le_of_ne v ab.symm⟩
  rintro ⟨bc,ac,ab⟩
  exact ⟨⟨⟨by linarith [dist_nonneg (x := b) (y := c)],bc.ne'⟩,ac.ne'⟩,ab.ne'⟩

theorem strictTriples_iff (p : Fin 4 → E) :
    strictTriples (fun i j => dist (p i) (p j)) ↔
      vertexOK (p 0) (p 1) (p 2) (p 3) ∧ vertexOK (p 1) (p 0) (p 2) (p 3) ∧
      vertexOK (p 2) (p 0) (p 1) (p 3) ∧ vertexOK (p 3) (p 0) (p 1) (p 2) := by
  constructor
  · intro h
    have face (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :=
      (edge_height_iff (p i) (p j) (p k)).mpr
        ⟨h j k i jk ij.symm ik.symm,h i k j ik ij jk.symm,h i j k ij ik jk⟩
    have edge (i j k l : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l)
        (jl : j ≠ l) : edgeOK (p i) (p j) (p k) (p l) :=
      ⟨(face i j k ij ik jk).1,(face i j k ij ik jk).2,(face i j l ij il jl).2⟩
    unfold vertexOK
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
    all_goals apply edge <;> decide
  rintro ⟨a,b,_,_⟩ i j k ij ik jk
  have face {x y z w : E} (h : edgeOK x y z w) :=
    (edge_height_iff x y z).mp ⟨h.1,h.2.1⟩
  have other {x y z w : E} (h : edgeOK x y z w) :=
    (edge_height_iff x y w).mp ⟨h.1,h.2.2⟩
  obtain ⟨a1,a2,a3⟩ := face a.1
  obtain ⟨b1,b2,b3⟩ := other a.1
  obtain ⟨c1,c2,c3⟩ := other a.2.1
  obtain ⟨d1,d2,d3⟩ := other b.2.1
  have flip (x y z : E) (h : dist y x < dist y z + dist z x) : dist x y < dist x z + dist z y := by
    rwa [dist_comm x y,dist_comm x z,dist_comm z y,add_comm]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | assumption | apply flip; assumption | exact (ij rfl).elim | exact (ik rfl).elim |
      exact (jk rfl).elim

#print axioms directed_pair
#print axioms edgeFraction_dist
#print axioms vertex_sum_eq_edges
#print axioms edge_height_iff
#print axioms strictTriples_iff
end ATG.Geo
