import ErrorSpectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Counting correction positions and passing to the modular inequality.
The finite network comparison is a hypothesis, isolated in BoxComparison. -/
noncomputable section
namespace ATG.Modular
open Real Finset ATG.ErrorSpectrum

structure Counts where
  z : ℕ
  l : ℕ
  g : ℕ

def ways (c : Counts) : ℕ :=
  (c.z+c.l+c.g).choose (c.z+c.l) * (c.z+c.l).choose c.z

def bits (c : Counts) := log (ways c) / log 2
def info (x : ℝ) := -log x / log 2

private theorem binomial (j k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^j*y^k*((j+k).choose j : ℝ) ≤ (x+y)^(j+k) := by
  rw [add_pow]
  simpa using single_le_sum
    (f := fun i => x^i*y^(j+k-i)*((j+k).choose i : ℝ))
    (fun i _ => by positivity) (mem_range.mpr (show j < j+k+1 by omega))

/-- Test the type class against the cutoff distribution, not its empirical law.
This avoids differentiating entropy at a vanishing correction fraction. -/
theorem type_bound (c : Counts) {t a b : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hb : 0 < b) (hm : t+a+b = 1) :
    bits c ≤ c.z*info t + c.l*info a + c.g*info b := by
  have hw : 0 < (ways c : ℝ) := by
    unfold ways
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have h : (ways c : ℝ)*t^c.z*a^c.l*b^c.g ≤ 1 := by
    have h₁ := binomial c.z c.l ht.le ha.le
    have h₂ := binomial (c.z+c.l) c.g (add_nonneg ht.le ha.le) hb.le
    rw [hm, one_pow] at h₂
    apply le_trans _ h₂
    unfold ways
    push_cast
    convert mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ b^c.g*((c.z+c.l+c.g).choose (c.z+c.l) : ℝ) by positivity) using 1 <;> ring
  have lh := log_nonpos (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul hw.ne' (by positivity), log_pow, log_pow, log_pow] at lh
  unfold bits info
  apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
  have hp : 0 < log 2 := log_pos (by norm_num)
  simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']
  linarith

structure Profile where
  n : ℕ
  count : Fin n → Counts

namespace Profile
variable (p : Profile)
def Z : ℝ := ∑ i, ((p.count i).z : ℝ)
def L : ℝ := ∑ i, ((p.count i).l : ℝ)
def G : ℝ := ∑ i, ((p.count i).g : ℝ)
def volume := p.Z + p.L + p.G
def cost := ∑ i, bits (p.count i)

theorem cost_le {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hm : t+a+b = 1) :
    p.cost ≤ p.Z*info t + p.L*info a + p.G*info b := by
  unfold cost Z L G
  simp only [sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun i _ => type_bound _ ht ha hb hm

end Profile
#print axioms type_bound

/-- Required interface to the geometric flux and probe arguments. For each
strict pair of cutoffs and each positive per-tile slack there is a retained
count profile whose total selector and correction budget covers the deficit.
The centers may have different multiplicities. -/
def BoxComparison (α β d KL KG Δ : ℝ) : Prop :=
  ∀ a b δ : ℝ, α < a → β < b → a+b < 1 → 0 < δ →
    ∃ p : Profile, 0 < p.volume ∧ p.L ≤ a*p.volume ∧ p.G ≤ b*p.volume ∧
      p.Z*d ≤ p.L*KL + p.G*KG + Δ*p.cost + δ*p.volume

private theorem info_nn {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) : 0 ≤ info x :=
  div_nonneg (neg_nonneg.mpr (log_nonpos hx.le hu)) (log_pos (by norm_num)).le

theorem finite_bound {t a b δ d KL KG Δ : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hb : 0 < b) (hm : t+a+b = 1) (hs : 0 ≤ δ) (hl : 0 ≤ KL) (hg : 0 ≤ KG)
    (hd : 0 ≤ Δ) (p : Profile) (hv : 0 < p.volume)
    (cl : p.L ≤ a*p.volume) (cg : p.G ≤ b*p.volume)
    (balance : p.Z*d ≤ p.L*KL + p.G*KG + Δ*p.cost + δ*p.volume) :
    t*d ≤ a*KL + b*KG + Δ*entropy t a b + δ := by
  have hz : t*p.volume ≤ p.Z := by
    have h : t*p.volume + a*p.volume + b*p.volume = p.volume := by
      rw [← add_mul, ← add_mul, hm, one_mul]
    have eq : p.volume = p.Z+p.L+p.G := rfl
    linarith only [h, eq, cl, cg]
  have zl : t*p.L ≤ a*p.Z := by
    linarith only [mul_le_mul_of_nonneg_left cl ht.le, mul_le_mul_of_nonneg_left hz ha.le]
  have zg : t*p.G ≤ b*p.Z := by
    linarith only [mul_le_mul_of_nonneg_left cg ht.le, mul_le_mul_of_nonneg_left hz hb.le]
  have hc : t*p.cost ≤ p.Z*entropy t a b := by
    rw [show entropy t a b = t*info t + a*info a + b*info b by
      unfold entropy info; ring]
    linarith only [mul_le_mul_of_nonneg_left (p.cost_le ht ha hb hm) ht.le,
      mul_le_mul_of_nonneg_right zl (info_nn ha (by linarith)),
      mul_le_mul_of_nonneg_right zg (info_nn hb (by linarith))]
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (mul_pos ht hv) hz)
  linarith only [mul_le_mul_of_nonneg_left balance ht.le,
    mul_le_mul_of_nonneg_right zl hl, mul_le_mul_of_nonneg_right zg hg,
    mul_le_mul_of_nonneg_left hc hd, mul_le_mul_of_nonneg_left hz hs]

open Filter Topology

theorem modular {α β d KL KG Δ : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (ht : 0 < 1-α-β) (hl : 0 ≤ KL) (hg : 0 ≤ KG) (hd : 0 ≤ Δ)
    (box : BoxComparison α β d KL KG Δ) :
    (1-α-β)*d ≤ α*KL + β*KG + Δ*entropy (1-α-β) α β := by
  let f := fun x : ℝ => (1-(α+x)-(β+x))*d
  let g := fun x : ℝ => (α+x)*KL + (β+x)*KG + Δ*entropy (1-(α+x)-(β+x)) (α+x) (β+x) + x
  have hf : Continuous f := by unfold f; fun_prop
  have hh : Continuous g := by unfold g entropy; fun_prop
  have he : f ≤ᶠ[𝓝[>] (0:ℝ)] g := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < (1-α-β)/2 by linarith))] with x hx hx'
    change 0 < x at hx
    change x < (1-α-β)/2 at hx'
    obtain ⟨p,hv,cl,cg,bal⟩ := box (α+x) (β+x) x (by linarith) (by linarith) (by linarith) hx
    exact finite_bound (by linarith) (by linarith) (by linarith) (by ring) hx.le hl hg hd p hv cl cg bal
  have h := le_of_tendsto_of_tendsto
    (hf.continuousAt.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (hh.continuousAt.continuousWithinAt (s := Set.Ioi 0) (x := 0)) he
  simpa [f,g] using h

#print axioms modular

/-- The v0.6 spectral corollary now needs the finite comparison instead
of the modular inequality. β may vanish, as may the norm error. -/
theorem spectral_from_box {α β w P KL KG χ Δ : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (ht : 0 < 1-α-β) (hl : 0 ≤ KL) (hg : 0 ≤ KG) (hd : 0 ≤ Δ)
    (cl : KL ≤ χ) (cg : KG ≤ χ) (box : BoxComparison α β (w-P) KL KG Δ) :
    lower w (1-α-β) α β χ Δ (entropy (1-α-β) α β) ≤ P :=
  (spectral ht ha hb (by ring) hd cl cg (modular ha hb ht hl hg hd box)).2

#print axioms spectral_from_box
end ATG.Modular
