import LiftSharedTrace

/-! A replay trace removes fresh positions at every return. The first
group may be empty. Its successor groups have at least r positions. -/
namespace ATG.Shared.Schedule
open ATG.Radix Finset
variable {I P : Type} [DecidableEq I] (S : Schedule P)

def Valid : Finset I → ℤ → ℕ → Route I P → Prop
  | s, d, _, .stop u e => u = s ∧ e = d ∧ s.card ≤ S.cut
  | _, _, 0, .step _ _ _ _ => False
  | s, d, g+1, .step t q p rest =>
    t ⊆ s ∧ q ⊆ s \ t ∧ S.r ≤ t.card ∧ S.cut < s.card ∧
    ((S.M+S.h*(S.r-1) : ℕ) : ℤ) ≤ d ∧
    Valid ((s \ t) \ q) (d+S.e p) g rest

variable [Fintype P]

theorem valid_routes (g : ℕ) (s : Finset I) (d : ℤ) (fuel : s.card ≤ g*S.r)
    (a : Route I P) (ha : a ∈ S.routes g s d) : S.Valid s d g a := by
  induction g generalizing s d a with
  | zero =>
    simp only [routes,List.mem_singleton] at ha
    subst a
    rw [Valid]
    rw [zero_mul] at fuel
    exact ⟨rfl,rfl,by omega⟩
  | succ g ih =>
    rw [routes] at ha
    split at ha
    · simp only [List.mem_singleton] at ha
      subst a
      rw [Valid]
      exact ⟨rfl,rfl,by assumption⟩
    split at ha
    · simp at ha
    simp only [gather,List.mem_flatMap,mem_toList,mem_powerset] at ha
    obtain ⟨t,ht,ha⟩ := ha
    split at ha
    · simp at ha
    simp only [List.mem_flatMap,mem_toList,mem_powerset] at ha
    obtain ⟨q,hq,p,_,ha⟩ := ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
    rw [Valid]
    refine ⟨ht,hq,by omega,by omega,by omega,ih _ _ ?_ l hl⟩
    have le := card_le_card (sdiff_subset : (s \ t) \ q ⊆ s \ t)
    rw [card_sdiff ht] at le
    rw [Nat.succ_mul] at fuel
    omega

theorem valid_history {b Q g : ℕ} (fuel : b ≤ g*S.r)
    (a : (Fin b → Fin (S.M+2)) × Route (Fin b) P) (ha : a ∈ S.histories (Fin b) Q g) :
    degree Q a.1 < S.M ∧
    ∃ t p rest, t ⊆ (activePos a.1)ᶜ ∧ a.2 = .step ∅ t p rest ∧
      S.Valid ((activePos a.1)ᶜ \ t) ((degree Q a.1 : ℤ)+S.e p) g rest := by
  simp only [histories,gather,List.mem_flatMap,mem_toList] at ha
  obtain ⟨p,hp,ha⟩ := ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  simp only [initialRoutes,gather,List.mem_flatMap,mem_toList,mem_powerset] at hl
  obtain ⟨t,ht,j,_,hl⟩ := hl
  obtain ⟨tail,mem,rfl⟩ := List.mem_map.mp hl
  refine ⟨(mem_filter.mp hp).2,t,j,tail,ht,rfl,S.valid_routes _ _ _ ?_ _ mem⟩
  exact (show ((activePos p)ᶜ \ t).card ≤ b by simpa using card_le_univ ((activePos p)ᶜ \ t)).trans fuel

#print axioms valid_history
end ATG.Shared.Schedule
