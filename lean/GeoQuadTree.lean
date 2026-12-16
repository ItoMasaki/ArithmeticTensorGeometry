import GeoQuadBuild
import GeoQuadFactor
import GeoQuadSupport

/-! Redistribute the two lighter balanced cuts. All losses are charged
to the six pairs, keeping the total width fixed. Triple widths follow
by summing over the three pairs in the triple. -/
noncomputable section
namespace ATG.Geo
open Finset

/-- Allocate losses t and c-t to the two shorter matchings.
The remaining loss 2(b-t) is split between distances x and y. -/
private theorem allocate {b c x y p : ℝ}
    (hc : 0 ≤ c) (hb : c ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (h₁ : 2*(b-c) ≤ p*(x+y)) (h₂ : 2*b ≤ p*(x+y+2*(b+c)))
    (h₃ : c ≤ 2*p*(b+c)) :
    ∃ t v : ℝ, c ≤ 2*t ∧ t ≤ c ∧ t ≤ p*(b+c) ∧
      0 ≤ v ∧ v ≤ b-t ∧ 2*v ≤ p*x ∧ 2*(b-t-v) ≤ p*y := by
  let t := min c (p*(b+c))
  have lo : c/2 ≤ t := le_min (by linarith) (by linarith)
  have hi : t ≤ c := min_le_left _ _
  have room : b-p*(x+y)/2 ≤ t := le_min (by linarith) (by linarith)
  refine ⟨t,min (b-t) (p*x/2),by linarith,hi,min_le_right _ _,
    le_min (by linarith) (by positivity),min_le_left _ _,?_,?_⟩
  · linarith only [min_le_right (b-t) (p*x/2)]
  have : b-t-p*y/2 ≤ min (b-t) (p*x/2) :=
    le_min (by linarith [mul_nonneg hp hy]) (by linarith)
  linarith only [this]

variable {P : Cuts (Fin 4)} {e : Equiv.Perm (Fin 4)} {s0 s1 s2 s3 a b c : ℝ}

/-- One tree works for all supports simultaneously. The input need
only be a nonnegative cut measure with balanced masses in order. -/
theorem profile_tree (H : Profile P e s0 s1 s2 s3 a b c)
    (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3)
    (hc : 0 ≤ c) (hb : c ≤ b) (ha : b ≤ a) :
    let C := width P.w {e 0,e 3} + width P.w {e 1,e 2}
    ∃ Q : Cuts (Fin 4), Q.OneBalanced ∧ width Q.w univ = width P.w univ ∧
      (∀ s, width Q.w s ≤ width P.w s) ∧
      ∀ s, (quadFactor b c C)⁻¹ * width P.w s ≤ width Q.w s := by
  let C := width P.w {e 0,e 3} + width P.w {e 1,e 2}
  let r := (quadFactor b c C)⁻¹
  have large : 4*b ≤ C := by
    unfold C
    linarith only [H.d03,H.d12,h0,h1,h2,h3,ha]
  obtain ⟨hp,i,j,k⟩ := quadFactor_losses hc hb large
  obtain ⟨t,v,lo,hi,cap,nv,bv,left,right⟩ := allocate hc hb
    (width_nonneg P.w P.nn {e 0,e 3}) (width_nonneg P.w P.nn {e 1,e 2}) hp i j k
  have mid : 0 ≤ a-b+2*t-c := by linarith
  obtain ⟨Q,one,G⟩ := build_profile e
    (show 0 ≤ s0+b-t+c/2-v by linarith) (show 0 ≤ s1+c/2+v by linarith)
    (show 0 ≤ s2+c/2+v by linarith) (show 0 ≤ s3+b-t+c/2-v by linarith) mid
  have total : width Q.w univ = width P.w univ := by linarith only [G.total,H.total]
  have h01 : width P.w {e 0,e 1} - width Q.w {e 0,e 1} = t :=
    by linarith only [G.d01,H.d01]
  have h23 : width P.w {e 2,e 3} - width Q.w {e 2,e 3} = t :=
    by linarith only [G.d23,H.d23]
  have h02 : width P.w {e 0,e 2} - width Q.w {e 0,e 2} = c-t :=
    by linarith only [G.d02,H.d02]
  have h13 : width P.w {e 1,e 3} - width Q.w {e 1,e 3} = c-t :=
    by linarith only [G.d13,H.d13]
  have h03 : width P.w {e 0,e 3} - width Q.w {e 0,e 3} = 2*v :=
    by linarith only [G.d03,H.d03]
  have h12 : width P.w {e 1,e 2} - width Q.w {e 1,e 2} = 2*(b-t-v) :=
    by linarith only [G.d12,H.d12]
  refine ⟨Q,one,total,?_,?_⟩
  · have dom : ∀ s, 1 * width Q.w s ≤ width P.w s := by
      apply quad_width_le e <;>
        linarith only [total,h01,h23,h02,h13,h03,h12,hc,lo,hi,nv,bv]
    simpa using dom
  have small {s} (base : b+c ≤ width P.w s)
      (bound : width P.w s - width Q.w s ≤ t) : r * width P.w s ≤ width Q.w s := by
    have loss := bound.trans (cap.trans (mul_le_mul_of_nonneg_left base hp))
    change _ ≤ (1-r)*width P.w s at loss
    linarith only [loss]
  apply quad_width_le e
  · rw [total]
    exact mul_le_of_le_one_left (width_nonneg _ P.nn _) (sub_nonneg.mp hp)
  · exact small (by linarith only [H.d01,h0,h1]) h01.le
  · exact small (by linarith only [H.d23,h2,h3]) h23.le
  · exact small (by linarith only [H.d02,h0,h2,ha]) (by linarith only [h02,lo])
  · exact small (by linarith only [H.d13,h1,h3,ha]) (by linarith only [h13,lo])
  · linarith only [h03,left]
  · linarith only [h12,right]

#print axioms profile_tree
end ATG.Geo
