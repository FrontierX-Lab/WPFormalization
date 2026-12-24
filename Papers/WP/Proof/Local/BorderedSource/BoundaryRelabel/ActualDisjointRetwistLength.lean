import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineTreeRetwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineRetwistWallOrbit
import Papers.WP.Proof.Local.BorderedWP.Coordinates

/-! The exact marked word of each reference cuff retains its
original conjugacy class and hence its physical length under a raw twist. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.CoreMarking (physicalLength_conjugate)

/-- A true original physical twist preserves the actual length of every
reference primitive. Both dividing and HNN relations are covered. -/
theorem original_physical_twist_preserves_reference_cuff_length
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P g) (i j : Fin (pantsDimension g n))
    (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (hTw : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    physicalLength (tau.val.hom (D.axis j).deck) = physicalLength (rho.val.hom (D.axis j).deck) := by
  let A := D.axis
  have hA : IsSimpleCut R.val A := ⟨D.simple,D.disjoint⟩
  obtain ⟨o,_,_,_,_,_,_,hFix,_⟩ := actual_fine_retained_wall_has_based_shores R.val A j (D.sides j) hA
  obtain ⟨Q,h⟩ := hTw
  have hQ : NormalizesImageAxis rho.val (A i).deck Q := by
    rcases h with h | ⟨_,_,h⟩
    · exact h.2.1
    · exact h.1
  obtain ⟨c,hc⟩ := original_fine_retwist_reads_raw_physical_twist A i (D.sides i) hA rho.val tau.val Q t hQ h o
  let w := original_fine_retwist_weight A i (D.sides i) rho.val Q t
  let hT := native_dualGraph_isTree R.val A hA
  have hw (x y : Vertex R.val A) (_ : (dualGraph R.val A).Adj x y) : w y x = (w x y)⁻¹ :=
    (original_fine_retwist_weight_properties A i (D.sides i) hA rho.val Q hQ t).1 x y
  have hC := hc (A j).deck
  rw [original_fine_retwist_deck_eval,hFix,treePathProduct_self hT w hw,one_mul] at hC
  rw [hC,physicalLength_conjugate]

#print axioms original_physical_twist_preserves_reference_cuff_length

end WP.V5.BoundaryRelabelProposal
