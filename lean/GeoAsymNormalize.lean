import GeoAsymTriangular
import GeoAsymFrame
import GeoAsymPrice

/-! The boundary of the six-coordinate cube covers every nonzero
Euclidean shape after translation, orthogonal changes of coordinates
and a common dilation. No independence of the three vectors is needed. -/
noncomputable section
namespace ATG.Geo
open Finset ATG.Precision

theorem frame_width_smul (r : ℝ) (hr : 0 ≤ r) (x : Fin 6 → ℝ) :
    frameWidth (r • x) = r * frameWidth x := by
  rw [frameWidth,gramFrame_smul]
  exact (gaussian_geometry _ _).2.2.1 _ r hr

theorem gramUnit_frame {p : Fin 4 → GramPoint} (hp : p ∈ gramUnit) :
    ∃ x, FrameValid x ∧ frameDistance x = fun i j => dist (p i) (p j) := by
  obtain ⟨y,pairs⟩ := gram_triangular p hp.1
  have unit : frameWidth y = 1 :=
    (meanWidth_congr univ univ_nonempty _ _ pairs).trans hp.2
  obtain ⟨i,_,h⟩ := exists_max_image univ (fun j => |y j|) univ_nonempty
  have bound (j : Fin 6) : |y j| ≤ |y i| := h j (mem_univ j)
  have hi : 0 < |y i| := by
    apply lt_of_not_ge
    intro hz
    have zero : y = (0:ℝ) • y := by
      funext j
      simpa using abs_nonpos_iff.mp ((bound j).trans hz)
    have w := frame_width_smul 0 le_rfl y
    rw [← zero,unit] at w
    norm_num at w
  refine ⟨|y i|⁻¹ • y,⟨?_,i,?_⟩,?_⟩
  · intro j
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hi),inv_mul_le_iff₀ hi,
      mul_one]
    exact bound j
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hi),inv_mul_cancel₀ hi.ne']
  funext j k
  rw [frameDistance,frame_width_smul _ (inv_pos.mpr hi).le,unit,mul_one,gramFrame_smul,
    Pi.smul_apply,Pi.smul_apply,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hi),
    mul_div_cancel_left₀ _ (inv_pos.mpr hi).ne',pairs]

theorem gram_frame_normalize (P : Cuts (Fin 4)) (full : GramFull P)
    (pos : 0 < width P.w univ) :
    ∃ x, FrameValid x ∧ frameDistance x = fun i j => cutDistance P i j / width P.w univ := by
  obtain ⟨p,hp,w⟩ := gramUnit_normalize P full pos
  obtain ⟨x,hx,h⟩ := gramUnit_frame hp
  refine ⟨x,hx,h.trans ?_⟩
  funext i j
  rw [cutDistance,w {i,j} (by simp),gaussian_pair,mul_div_cancel_left₀ _ pos.ne']

theorem frame_realization {x : Fin 6 → ℝ} (hx : FrameValid x) :
    ∃ P : Cuts (Fin 4), GramFull P ∧ 0 < width P.w univ ∧
      frameDistance x = fun i j => cutDistance P i j / width P.w univ := by
  obtain ⟨P,w,pairs⟩ := hilbert_cuts (gramFrame x)
  have total : width P.w univ = frameWidth x :=
    (w _ univ_nonempty).trans (hilbert_realization _ _ _ _ (fun _ _ => rfl))
  refine ⟨P,gram_full_of_hilbert P _ w,(zero_lt_one.trans_le (frame_width_ge hx)).trans_eq
    total.symm,?_⟩
  funext i j
  rw [frameDistance,cutDistance,pairs,total]

/-- A proposed uniform margin, in bits per unit of full width. -/
def AsymBound (d : Fin 4 → ℕ) (k : ℕ) (a b m : ℝ) : Prop :=
  ∀ P : Cuts (Fin 4), GramFull P → width P.w univ * m ≤
    P.quoteSupply Clifford.S (asymBits d) k - diagonalCost P a b

theorem asym_frame_iff (d : Fin 4 → ℕ) (k : ℕ) (a b m : ℝ) :
    AsymBound d k a b m ↔ ∀ x, FrameValid x → m ≤ asymPrice d k a b (frameDistance x) := by
  constructor
  · intro bound x hx
    obtain ⟨P,full,pos,h⟩ := frame_realization hx
    have le := bound P full
    rw [asym_quote P pos,← h] at le
    exact le_of_mul_le_mul_left le pos
  intro bound P full
  rcases (width_nonneg P.w P.nn univ).eq_or_lt with z|pos
  · simp [diagonalCost,cutDistance,Cuts.quoteSupply,sumPrice,Cuts.width_of_zero_total z.symm]
  obtain ⟨x,hx,h⟩ := gram_frame_normalize P full pos
  rw [asym_quote P pos,← h]
  exact mul_le_mul_of_nonneg_left (bound x hx) pos.le

#print axioms frame_width_smul
#print axioms gramUnit_frame
#print axioms gram_frame_normalize
#print axioms frame_realization
#print axioms asym_frame_iff
end ATG.Geo
