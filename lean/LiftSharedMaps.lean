import LiftJoin
import LiftSum

/-! Local maps on selected positions. Joins multiply disjoint maps and
sums use a common copy index at every party. -/
noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Precision ATG.Lift Finset

variable {ι : Type} {A B : ι → Type} {b : ℕ}

abbrev Out (A : ι → Type) (b : ℕ) := Key (Axis A b)

def pick (s : Finset (Fin b)) (x : Out A b) : Out A s.card :=
  fun i j => x i (s.equivFin.symm j).val

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (B i)]
    {Y : Tensor B} {s t : Finset (Fin b)} {f g : Out A b → ℝ}

def OnBlock (Y : Tensor B) (s : Finset (Fin b)) (f : Out A b → ℝ) : Prop :=
  ∃ (U : Out A s.card → ℝ) (m h : ℕ), Rep (power Y s.card) U m h ∧
    ∀ x, U (pick s x) = f x

theorem OnBlock.join (a : OnBlock Y s f) (c : OnBlock Y t g) (h : Disjoint s t) :
    OnBlock Y (s ∪ t) (fun x => f x * g x) := by
  obtain ⟨U,m,k,pu,eu⟩ := a
  obtain ⟨V,n,l,pv,ev⟩ := c
  let e := ((Equiv.sumCongr s.equivFin.symm t.equivFin.symm).trans
    (Equiv.Finset.union s t h)).trans (s ∪ t).equivFin
  refine ⟨_,_,_,pu.join pv e,fun x => ?_⟩
  dsimp only
  rw [← eu x,← ev x]
  simp [pick,e]
  rfl

theorem OnBlock.split (ht : t ⊆ s) (a : OnBlock Y t f) (c : OnBlock Y (s \ t) g) :
    OnBlock Y s (fun x => f x * g x) := by
  have r := a.join c disjoint_sdiff_self_right
  rwa [union_sdiff_of_subset ht] at r

theorem OnBlock.sum {J : Type} (z : Finset J) (F : J → Out A b → ℝ)
    (ok : ∀ j ∈ z, OnBlock Y s (F j)) :
    OnBlock Y s (fun x => ∑ j ∈ z, F j x) := by
  classical
  have all := fun j : ↥z => ok j j.property
  unfold OnBlock at all
  choose U m h rep eq using all
  have row (j : ↥z) := (rep j).mono (le_sup (f := m) (mem_univ j))
    (le_sup (f := h) (mem_univ j))
  refine ⟨_,_,_,Rep.sum row,fun x => ?_⟩
  dsimp only
  rw [← sum_attach z (fun j => F j x)]
  exact sum_congr rfl fun j _ => eq j x

theorem OnBlock.zero (Y : Tensor B) (s : Finset (Fin b)) :
    OnBlock Y s (fun _ : Out A b => (0 : ℝ)) := by
  refine ⟨fun _ => 0,0,0,⟨Empty,inferInstance,fun _ _ _ _ => 0,by simp,by simp,?_⟩,fun _ => rfl⟩
  funext x
  simp [runK]

theorem OnBlock.full (a : OnBlock Y univ f) :
    ∃ m h, Rep (power Y b) f m h := by
  obtain ⟨U,m,h,⟨J,inst,F,size,bd,eq⟩,eu⟩ := a
  have card : (univ : Finset (Fin b)).card = b := by simp
  let e : Fin (univ : Finset (Fin b)).card ≃ Fin b := finCongr card
  refine ⟨m,h,J,inst,fun i j x y => F i j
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

theorem OnBlock.residual (unit : ∃ y, Y y = 1) (s : Finset (Fin b)) (c : ℝ)
    (N : Fin b → Key A → ℝ) :
    OnBlock Y s (fun x => c * ∏ i ∈ s, N i (fun k => x k i)) := by
  obtain ⟨y,hy⟩ := unit
  let U : Out A s.card → ℝ := fun x =>
    c * ∏ i, N (s.equivFin.symm i).val (fun k => x k i)
  obtain ⟨K,hK⟩ := (Set.finite_range (fun u => ‖U u‖)).bddAbove
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ) < 2)
  have one : ∃ u, power Y s.card u = 1 := ⟨fun k _ => y k,by simp [power,hy]⟩
  refine ⟨U,_,h,Rep.dense one (fun u => (hK ⟨u,rfl⟩).trans hh.le),fun x => ?_⟩
  dsimp only
  rw [← prod_attach s (fun i => N i (fun k => x k i))]
  change _ = c * ∏ i : ↥s, N i.val (fun k => x k i.val)
  rw [← s.equivFin.symm.prod_comp]
  rfl

#print axioms OnBlock.full
#print axioms OnBlock.join
#print axioms OnBlock.residual
end ATG.Shared
