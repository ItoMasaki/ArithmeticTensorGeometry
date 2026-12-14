import LiftSharedMaps

/-! Quantitative restrictions on a subset of block positions. -/
noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Precision ATG.Lift Finset
variable {ι : Type} {A B : ι → Type} {b m h n k : ℕ}

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (B i)]
    {Y : Tensor B} {s t : Finset (Fin b)} {f g : Out A b → ℝ}

def Cost (Y : Tensor B) (s : Finset (Fin b)) (f : Out A b → ℝ) (m h : ℕ) : Prop :=
  ∃ (U : Out A s.card → ℝ), Rep (power Y s.card) U m h ∧
    ∀ x, U (pick s x) = f x

theorem Cost.join (a : Cost Y s f m k) (c : Cost Y t g n h) (dis : Disjoint s t) :
    Cost Y (s ∪ t) (fun x => f x * g x) (m*n) (k+h) := by
  obtain ⟨U,pu,eu⟩ := a
  obtain ⟨V,pv,ev⟩ := c
  let e := ((Equiv.sumCongr s.equivFin.symm t.equivFin.symm).trans
    (Equiv.Finset.union s t dis)).trans (s ∪ t).equivFin
  refine ⟨_,pu.join pv e,fun x => ?_⟩
  dsimp only
  rw [← eu x,← ev x]
  simp [pick,e]
  rfl

theorem Cost.split (ht : t ⊆ s) (a : Cost Y t f m k) (c : Cost Y (s \ t) g n h) :
    Cost Y s (fun x => f x * g x) (m*n) (k+h) := by
  have r := a.join c disjoint_sdiff_self_right
  rwa [union_sdiff_of_subset ht] at r


theorem Cost.mono (a : Cost Y s f m h) (hm : m ≤ n) (hh : h ≤ k) : Cost Y s f n k := by
  obtain ⟨U,p,e⟩ := a
  exact ⟨U,p.mono hm hh,e⟩

theorem Cost.zero (Y : Tensor B) (s : Finset (Fin b)) (m h : ℕ) :
    Cost Y s (fun _ : Out A b => (0 : ℝ)) m h := by
  refine ⟨fun _ => 0,⟨Empty,inferInstance,fun _ _ _ _ => 0,by simp,by simp,?_⟩,fun _ => rfl⟩
  funext x
  simp [runK]

theorem Cost.full (a : Cost Y univ f m h) :
    Rep (power Y b) f m h := by
  obtain ⟨U,⟨J,inst,F,size,bd,eq⟩,eu⟩ := a
  have card : (univ : Finset (Fin b)).card = b := by simp
  let e : Fin (univ : Finset (Fin b)).card ≃ Fin b := finCongr card
  refine ⟨J,inst,fun i j x y => F i j
    (fun k => x ((univ : Finset (Fin b)).equivFin.symm k).val) (fun k => y (e k)),
    size,fun i j x y => bd _ _ _ _,?_⟩
  funext x
  rw [← eu x,← eq]
  unfold runK
  refine sum_congr rfl fun j _ => ?_
  let E : Out B b ≃ Out B (univ : Finset (Fin b)).card :=
    Equiv.piCongrRight fun _ => Equiv.arrowCongr e.symm (Equiv.refl _)
  apply Fintype.sum_equiv E
  intro y
  have pe : power Y b y = power Y _ (E y) := by
    unfold power
    rw [← e.prod_comp]
    rfl
  rw [pe]
  rfl

variable [Nonempty ι] [∀ i, Fintype (A i)]

theorem Cost.residual (unit : ∃ y, Y y = 1) (s : Finset (Fin b)) (c : ℝ)
    (N : Fin b → Key A → ℝ) (hc : |c| ≤ (2:ℝ)^h) (hn : ∀ i ∈ s, ∀ x, |N i x| ≤ (2:ℝ)^k) :
    Cost Y s (fun x => c * ∏ i ∈ s, N i (fun k => x k i)) ((Fintype.card (Key A)+1)^s.card) (h+k*s.card) := by
  obtain ⟨y,hy⟩ := unit
  let U : Out A s.card → ℝ := fun x =>
    c * ∏ i, N (s.equivFin.symm i).val (fun k => x k i)
  have mag (u : Out A s.card) : ‖U u‖ ≤ 2^(h+k*s.card) := by
    rw [Real.norm_eq_abs]
    unfold U
    rw [abs_mul,abs_prod,pow_add,pow_mul]
    refine mul_le_mul hc ?_ (by positivity) (by positivity)
    have e := prod_le_prod (s := (univ : Finset (Fin s.card)))
      (f := fun i => |N (s.equivFin.symm i).val (fun l => u l i)|)
      (g := fun _ => (2:ℝ)^k) (fun _ _ => abs_nonneg _)
      (fun i _ => hn _ (s.equivFin.symm i).property _)
    simpa using e
  have cnt : Fintype.card (Out A s.card) ≤ (Fintype.card (Key A)+1)^s.card := by
    apply le_trans _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    simp only [Out,Key,Axis,Fintype.card_pi,Fintype.card_fun,Fintype.card_fin,prod_pow,prod_const,card_univ]
    exact le_rfl
  have one : ∃ u, power Y s.card u = 1 := ⟨fun k _ => y k,by simp [power,hy]⟩
  refine ⟨U,(Rep.dense one mag).mono cnt le_rfl,fun x => ?_⟩
  dsimp only
  rw [← prod_attach s (fun i => N i (fun k => x k i))]
  change _ = c * ∏ i : ↥s, N i.val (fun k => x k i.val)
  rw [← s.equivFin.symm.prod_comp]
  rfl


#print axioms Cost.join
#print axioms Cost.full
#print axioms Cost.residual
end ATG.Shared
