import CompareRawAdd

/-! The zero tensor is least. The unit restricts from every nonzero
tensor, and a uniform diagonal indexed by all coordinates suffices
to produce any tensor. We place each coefficient on one fixed site. -/
namespace ATG.Ordinary.Raw
open ATG.ModOrder Finset
open scoped Classical

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι] (X : Raw ι K)

theorem res_zero_iff : X.Res 0 ↔ X.entry = 0 := by
  constructor
  · rintro ⟨_,eq⟩
    funext x
    rw [eq,test_zero,Pi.zero_apply]
  · intro hx
    refine ⟨fun _ _ _ => 0,fun x => ?_⟩
    rw [hx,test_zero,Pi.zero_apply]

variable [Nonempty ι]

theorem zero_res : (0 : Raw ι K).Res X := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨fun _ _ _ => 0,fun x => Empty.elim (x i)⟩

omit [Nonempty ι] in
private theorem weights (i₀ : ι) (a : K) (f : ι → K) :
    (∏ i, (if i = i₀ then a else 1) * f i) = a * ∏ i, f i := by
  rw [prod_mul_distrib]
  simp

theorem unit_res (nz : X.entry ≠ 0) : (1 : Raw ι K).Res X := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  change X.entry x ≠ 0 at hx
  refine ⟨fun i _ y => (if i = i₀ then (X.entry x)⁻¹ else 1) *
    (if x i = y then 1 else 0), fun _ => ?_⟩
  change (1 : K) = _
  symm
  calc
    _ = (X.entry x)⁻¹ * X.test (fun i y => if x i = y then 1 else 0) := by
      simp only [test,weights,mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ = 1 := by rw [test_delta,inv_mul_cancel₀ hx]

/-- Each input coordinate gets one diagonal copy. The different copies
contribute exactly the corresponding summands in a coordinate test. -/
theorem res_unit_copies : X.Res ((1 : Raw ι K).copies (Key X.axis)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun i u z => (if i = i₀ then X.entry z.1 else 1) *
    (if u = z.1 i then 1 else 0), fun x => ?_⟩
  rw [test_copies,← X.test_delta x]
  unfold test
  refine sum_congr rfl fun y _ => ?_
  change _ = ∑ _ : ι → Unit, (1 : K) * ∏ i, (if i = i₀ then X.entry y else 1) *
      (if x i = y i then 1 else 0)
  rw [Fintype.sum_unique,one_mul,weights]

#print axioms res_unit_copies
#print axioms res_zero_iff
#print axioms zero_res
#print axioms unit_res
end ATG.Ordinary.Raw
