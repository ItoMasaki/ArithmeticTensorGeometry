import LiftSharedTrace

noncomputable section
namespace ATG.Shared
open ATG.ModOrder ATG.Lift ATG.Radix Finset
variable {ι P : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype P]
    {A B : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {b : ℕ} {Y : Tensor B} (unit : ∃ y, Y y = 1)


variable (S : Schedule P) (v : Out A b → Values (Fin b) P) (N : Fin b → Key A → ℝ)
    (planes : ∀ t q, Disjoint t q → ∀ p, OnBlock Y (t ∪ q) (fun x => (v x t q p : ℝ)))

include unit planes


theorem route_maps (g : ℕ) (s : Finset (Fin b)) (d : ℤ)
    (a : Route (Fin b) P) (ha : a ∈ S.routes g s d) :
    OnBlock Y s (fun x => S.read (v x) (atKey N x) a) := by
  induction g generalizing s d a with
  | zero =>
    simp only [Schedule.routes,List.mem_singleton] at ha
    subst a
    exact OnBlock.residual unit s _ N
  | succ g ih =>
    rw [Schedule.routes] at ha
    split at ha
    · simp only [List.mem_singleton] at ha
      subst a
      exact OnBlock.residual unit s _ N
    split at ha
    · simp at ha
    simp only [gather,List.mem_flatMap,mem_toList,mem_powerset] at ha
    obtain ⟨t,ht,ha⟩ := ha
    split at ha
    · simp at ha
    simp only [List.mem_flatMap,mem_toList,mem_powerset] at ha
    obtain ⟨q,hq,p,_,ha⟩ := ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
    have dis : Disjoint t q := disjoint_sdiff_self_right.mono_right hq
    have both := union_subset ht (hq.trans sdiff_subset)
    have rem : (s \ t) \ q = s \ (t ∪ q) := by ext; simp; tauto
    have rest := ih _ _ _ hl
    rw [rem] at rest
    exact OnBlock.split both (planes t q dis p) rest

theorem history_maps (hd : 2 ≤ S.D) (Q g : ℕ) (Z T : Fin b → Key A → ℤ)
    (a : (Fin b → Fin (S.M+2)) × Route (Fin b) P) (ha : a ∈ S.histories (Fin b) Q g) :
    ∃ m h, Rep (power Y b) (fun x : Out A b =>
      S.replayTerm hd (v x) (atKey N x) (atInt Z x) (atInt T x) a) m h := by
  simp only [Schedule.histories,gather,List.mem_flatMap,mem_toList] at ha
  obtain ⟨p,_,ha⟩ := ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  simp only [Schedule.initialRoutes,gather,List.mem_flatMap,mem_toList,mem_powerset] at hl
  obtain ⟨t,ht,j,_,hl⟩ := hl
  obtain ⟨tail,mem,rfl⟩ := List.mem_map.mp hl
  have hplane := planes ∅ t (by simp) j
  rw [empty_union] at hplane
  have body := OnBlock.split ht hplane (route_maps unit S v N planes _ _ _ _ mem)
  let c : Fin b → Key A → ℝ := fun i k =>
    (coeff (Z i k) (Schedule.digit hd S.M (T i k)) (p i) : ℝ)
  have high := OnBlock.residual unit (activePos p) 1 c
  simp only [one_mul] at high
  exact (OnBlock.split (subset_univ _) high body).full

#print axioms history_maps
end ATG.Shared
