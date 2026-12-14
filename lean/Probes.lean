import Truncation

/-! Removal of the auxiliary probes from a finite network comparison. -/
noncomputable section
namespace ATG.Modular
open Real Finset ATG.ErrorSpectrum

theorem selector (p : Profile) : 0 ≤ p.cost ∧ p.cost ≤ 2*p.volume := by
  have hw (c : Counts) : 0 < ways c :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have log2 := log_pos (by norm_num : (1:ℝ) < 2)
  constructor
  · refine sum_nonneg fun i _ => div_nonneg (log_nonneg ?_) log2.le
    exact_mod_cast hw (p.count i)
  have h := p.cost_le (t := 1/3) (a := 1/3) (b := 1/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [← add_mul, ← add_mul, ← Profile.volume] at h
  have hc : info (1/3) ≤ 2 := by
    rw [info, div_le_iff₀ log2, one_div, log_inv, neg_neg]
    have h₁ := log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [log_pow] at h₁
    norm_num at h₁
    exact h₁
  have hv : 0 ≤ p.volume := by unfold Profile.volume Profile.Z Profile.L Profile.G; positivity
  exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hc hv)

/-- z,l,g are the three imaged values minus the target cost. x and y are
the lost lengths of the common and selector probes. j is the selector
value per bit. The last inequality is the remaining geometric input:
the imaged budget reaches the ideal flux up to slack per tile. -/
def ProbeComparison (α β d KL KG Δ : ℝ) : Prop :=
  ∀ a b s : ℝ, α < a → β < b → a+b < 1 → 0 < s →
    ∃ (p : Profile) (z l g j x y : ℝ),
      0 < p.volume ∧ p.L ≤ a*p.volume ∧ p.G ≤ b*p.volume ∧
      0 ≤ x ∧ 0 ≤ y ∧ z-x ≤ -d+s ∧ l-x ≤ KL+s ∧ g-x ≤ KG+s ∧ j-y ≤ Δ+s ∧
      (x+2*y)*p.volume ≤ p.Z*z+p.L*l+p.G*g+p.cost*j+s*p.volume

theorem remove_probes {α β d KL KG Δ : ℝ} (h : ProbeComparison α β d KL KG Δ) :
    BoxComparison α β d KL KG Δ := by
  intro a b δ ha hb hab hδ
  obtain ⟨p,z,l,g,j,x,y,hv,cl,cg,_,hy,hz,hl,hg,hj,flux⟩ :=
    h a b (δ/4) ha hb hab (by positivity)
  refine ⟨p,hv,cl,cg,?_⟩
  have hZ : 0 ≤ p.Z := by unfold Profile.Z; positivity
  have hL : 0 ≤ p.L := by unfold Profile.L; positivity
  have hG : 0 ≤ p.G := by unfold Profile.G; positivity
  obtain ⟨hc,hu⟩ := selector p
  have extra := mul_le_mul_of_nonneg_right hu (show 0 ≤ y+δ/4 by positivity)
  have z' := mul_le_mul_of_nonneg_left hz hZ
  have l' := mul_le_mul_of_nonneg_left hl hL
  have g' := mul_le_mul_of_nonneg_left hg hG
  have j' := mul_le_mul_of_nonneg_left hj hc
  unfold Profile.volume at flux extra ⊢
  linarith only [flux,extra,z',l',g',j']

theorem modular_from_probes {e KL KG Δ w P : ℝ} {b q : ℕ} (he : 0 ≤ e)
    (ht : 0 < theta e b q) (hl : 0 ≤ KL) (hg : 0 ≤ KG) (hd : 0 ≤ Δ)
    (h : ProbeComparison (alpha e) (beta b q) (w-P) KL KG Δ) :
    theta e b q * (w-P) ≤ alpha e*KL + beta b q*KG +
      Δ*entropy (theta e b q) (alpha e) (beta b q) :=
  modular (alpha_nonneg he) (by unfold beta; positivity) ht hl hg hd (remove_probes h)

#print axioms selector
#print axioms modular_from_probes
end ATG.Modular
