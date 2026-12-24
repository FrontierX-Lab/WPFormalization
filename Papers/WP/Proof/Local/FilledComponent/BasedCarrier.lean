import Papers.WP.Proof.Local.FilledComponent.ComponentTopology

/-! A simultaneous based carrier in the literal preimage of a genuine
filled interior. Its group is the actual stabilizer of that actual lifted
component; separate conjugacy classes never choose separate carriers. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.FilledComponent
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.WordClusters
open WP.V5.Local.ClusterHulls WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.Complement WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

/-- This is the ACTUAL covering subgroup of the actual filled lift at z. -/
def liftedSupportStabilizer (s : SupportCluster B hc h W D) (z : ℍ) :
    Subgroup (Deck (sourceGroup B.surface h)) :=
  MulAction.stabilizer (Deck (sourceGroup B.surface h))
    (connectedComponentIn (liftedInterior B hc h W D P s) z)

theorem componentStabilizer_eq_liftedSupportStabilizer
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (s : SupportCluster B hc h W D) (z : ℍ)
    (he : componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c =
      connectedComponentIn (liftedInterior B hc h W D P s) z) :
    componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c =
      liftedSupportStabilizer B hc h W D P s z := by
  ext g
  rw [mem_componentStabilizer_iff_region,he]
  rfl

/-- Every based original generator and its entire subgroup now belong to
one actual geometric covering subgroup of one actual filled supporting
piece, with one actual upstairs basepoint. No arbitrary carrier kappa. -/
theorem noncyclic_tuple_has_actual_filled_carrier {j : ℕ} (a : Fin j → PSL2)
    (hGamma : ∀ i, a i ∈ (sourceGroup B.surface h).val.group)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (hn : ¬IsCyclic (tupleGeneratedGroup a)) :
    ∃ (s : SupportCluster B hc h (shortBasedWords a) D) (z : ℍ),
      z ∈ liftedInterior B hc h (shortBasedWords a) D P s ∧
      tupleGeneratedGroup a ≤ (liftedSupportStabilizer B hc h (shortBasedWords a) D P s z).map
        (sourceGroup B.surface h).val.group.subtype := by
  obtain ⟨c,hcS,s,hs,hmeet⟩ := noncyclic_common_component_meets_support B hc h a hGamma D P hn
  let s' : SupportCluster B hc h (shortBasedWords a) D := ⟨s,hs⟩
  obtain ⟨z,hzR,hzU,he⟩ := component_meeting_support_eq B hc h (shortBasedWords a) D P c s' hmeet
  refine ⟨s',z,hzU,?_⟩
  rwa [← componentStabilizer_eq_liftedSupportStabilizer B hc h (shortBasedWords a) D P c s' z he]

end WP.V5.Local.FilledComponent
