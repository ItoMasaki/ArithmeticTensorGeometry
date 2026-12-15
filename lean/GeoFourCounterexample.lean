import GeoFourGap
import GeoFourRun
import GeoFourSchedule
import GeoFourEncode

/-! Two crossing balanced directions obstruct an unrestricted extension
of the three-site test to arbitrary cut measures. The network gives an
actual modular comparison, with a single copy and zero error. -/
namespace ATG.Geo
open ATG.ModOrder ATG.Precision Finset Filter

theorem network_of_room {I B : Type} [Fintype I] [Fintype B] [Nonempty B]
    {X : Based (Fin 4)} {S : I → Finset (Fin 4)} {x : I → ℕ} {Z : B → Type}
    [∀ b, Fintype (Z b)] {edge : Fin 2 → B → I} {h d : ℕ} {bits : B → ℕ}
    (hs : ∀ i, (S i).Nonempty) (net : Network X.entries S Z edge h)
    (size : ∀ b, Fintype.card (Z b) ≤ 2^bits b) (cap : ∀ a b, x (edge a b) = d)
    (room : (∑ b, bits b) < d) : X ≤ supply S x 1 :=
  network_le hs net ((schedule size cap room).mono fun _ slots => encode hs slots)

namespace Clifford

theorem square_comparison : target S t ≤ supply S x 1 := by
  obtain ⟨B,_,_,Z,_,bits,edge,h,net,size,cap,room⟩ := square_network
  exact network_of_room square_nonempty net size cap room

/-- Both hypotheses of a violation are proved for the very same menu. -/
theorem square_not_target : ¬ square.TargetTest S :=
  fun test => (not_le_of_gt square_gap) (test t x 1 square_comparison)

theorem square_no_flat :
    ¬ ∃ F : Flat S (fun i => width square.w (S i)) (width square.w univ),
        F.scale = width square.w univ := by
  rw [Cuts.flat_iff (by rw [square_total]; norm_num : 0 < width square.w univ)]
  exact fun h => square_not_target h.1

#print axioms network_of_room
#print axioms square_comparison
#print axioms square_not_target
#print axioms square_no_flat
end Clifford
end ATG.Geo
