import GeoWeighted

/-! At the two extreme widths every positive-weight cut has exactly
the prescribed crossing pattern. One such cut supplies the Flat laws. -/
noncomputable section
namespace ATG.Geo.Cuts
open ATG.Precision Finset
open scoped Classical

variable {ι I : Type} [Fintype ι] (P : Cuts ι)

theorem positive_cut (hp : 0 < width P.w univ) :
    ∃ L, 0 < P.w L ∧ Cross L univ := by
  rw [total] at hp
  have any : ∃ L, 0 < P.w L := by
    by_contra! no
    exact (not_le_of_gt hp) (sum_nonpos fun i _ => no i)
  obtain ⟨L,hl⟩ := any
  exact ⟨L,hl,Classical.byContradiction fun no => hl.ne' (P.proper L no)⟩

theorem full_cross {L s : Finset ι} (hl : 0 < P.w L)
    (eq : width P.w s = width P.w univ) : Cross L s := by
  by_contra no
  rw [total,width] at eq
  apply (ne_of_lt _) eq
  refine sum_lt_sum (fun k _ => ?_) ⟨L,mem_univ _,?_⟩
  · split
    · exact le_rfl
    · exact P.nn _
  · rwa [if_neg no]

theorem zero_off {L s : Finset ι} (hl : 0 < P.w L)
    (eq : width P.w s = 0) : ¬ Cross L s := by
  intro yes
  have h : P.w L ≤ width P.w s := by
    unfold width
    have le := single_le_sum (f := fun k => if Cross k s then P.w k else 0)
      (fun i _ => by dsimp only; split; exact P.nn _; exact le_rfl) (mem_univ L)
    simpa only [if_pos yes] using le
  exact (not_le_of_gt hl) (h.trans_eq eq)

variable [DecidableEq ι] [Nonempty ι] [Fintype I] [DecidableEq I] [Nonempty I]

theorem extreme_flat (S : I → Finset ι) (hp : 0 < width P.w univ)
    (extreme : ∀ i, width P.w (S i) = 0 ∨ width P.w (S i) = width P.w univ) :
    ∃ F : Flat S (fun i => width P.w (S i)) (width P.w univ), F.scale = width P.w univ := by
  obtain ⟨L,hl,hc⟩ := P.positive_cut hp
  have h : (fun i => width P.w (S i)) = fun i => spanPrice L (width P.w univ) (S i) := by
    funext i
    unfold spanPrice
    rcases extreme i with z|full
    · rwa [if_neg (P.zero_off hl z)]
    · rwa [if_pos (P.full_cross hl full)]
  rw [h]
  exact ⟨cutFlat S L hc hp,rfl⟩

#print axioms extreme_flat
end ATG.Geo.Cuts
