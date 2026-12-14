import LiftBudgetRoute

/-! Uniform resource bounds for each surviving high-digit history. -/
noncomputable section
namespace ATG.Shared.Budgeted
open ATG.ModOrder ATG.Lift ATG.Radix Finset

def copies (a b l g cut M q : ℕ) :=
  2^(l*(min g b+1)+b) * (a+1)^(cut+M/q)

def height (D b k M : ℕ) := D*(M+(2*k+2)*(b+1))

variable {ι P : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype P]
    {A B : ι → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (A i)]
    {b l k g q : ℕ} {Y : Tensor B} (S : Schedule P)
    (unit : ∃ y, Y y = 1) (hd : 2 ≤ S.D) (N : Fin b → Key A → ℝ)
    (small : ∀ i x, |N i x| ≤ 1) (v : Out A b → Values (Fin b) P)
    (planes : ∀ t u, Disjoint t u → ∀ p,
      Fits Y (t ∪ u) S.D l k (S.e p) (fun x => v x t u p))

include unit small planes in
theorem history (hq : 0 < q) (hr : 0 < S.r) (fuel : b ≤ g*S.r)
    (Z T : Fin b → Key A → ℤ)
    (a : (Fin b → Fin (S.M+2)) × Route (Fin b) P) (ha : a ∈ S.histories (Fin b) q g) :
    Rep (power Y b) (fun x : Out A b =>
      S.replayTerm hd (v x) (atKey N x) (atInt Z x) (atInt T x) a)
      (copies (Fintype.card (Key A)) b l g S.cut S.M q) (height S.D b k S.M) := by
  rcases a with ⟨p,path⟩
  obtain ⟨live,t,j,rest,ht,eq,valid⟩ := S.valid_history fuel _ ha
  dsimp only at live ht eq valid
  subst path
  have depth : g ≤ min g b ∨ ((activePos p)ᶜ \ t).card ≤ min g b := by
    have len : ((activePos p)ᶜ \ t).card ≤ b := by simpa using card_le_univ ((activePos p)ᶜ \ t)
    omega
  have tail := route unit hd N small v planes hr _ _ _ _ _ valid depth
  have init := planes ∅ t (by simp) j
  rw [empty_union] at init
  have body := step (S := S) ht init tail
  let c : Fin b → Key A → ℝ := fun i x =>
    (coeff (Z i x) (Schedule.digit hd S.M (T i x)) (p i) : ℝ)
  have digit (i) (hi : i ∈ activePos p) (x) : |c i x| ≤ (2:ℝ)^S.D := by
    apply le_trans _ (radix_bits _)
    have h := (single_le_sum (f := fun j => place q (p j)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans_lt live
    have hn := (mem_filter.mp hi).2
    unfold c
    generalize p i = z at hn h ⊢
    cases z using Fin.cases with
    | zero => simp at hn
    | succ z =>
      simp [place] at h
      simp only [coeff,Fin.cons_succ,Schedule.digit]
      exact_mod_cast (integerDigits hd S.M (T i x)).choose_spec.1 z (by omega)
  have high := Cost.residual unit (activePos p) 1 c (h := 0) (by simp) digit
  simp only [one_mul,zero_add] at high
  have result := (Cost.split (subset_univ _) high body).full
  have card : (activePos p).card ≤ b := by simpa using card_le_univ (activePos p)
  have restSize : (activePos p)ᶜ.card ≤ b := by simpa using card_le_univ (activePos p)ᶜ
  have paid := (highBounds p (fun _ => 0) (fun _ _ => 0) (D := S.D) (by simp) live).1
  have few := (Nat.le_div_iff_mul_le hq).mpr (paid.trans live.le)
  refine result.mono ?_ ?_
  · unfold copies
    rw [mul_left_comm,← pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega))
  · unfold height
    rw [← mul_add,Int.toNat_natCast]
    apply Nat.mul_le_mul_left
    have x := Nat.mul_le_mul_left k restSize
    have y := Nat.mul_le_mul_left (k+1) (Nat.add_le_add_right (min_le_right g b) 1)
    nlinarith only [x,y,live,card,Nat.zero_le k]

#print axioms history
end ATG.Shared.Budgeted
