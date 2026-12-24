import Papers.WP.Proof.Local.CarrierNormalizer.Actual
import Papers.WP.Proof.Local.PhysicalReindex.Coset

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Stage1.CarrierNormalizer
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.TupleAnnular WP.V5.Local.TupleIntegral
open WP.V5.Local.CosetUnfolding WP.V5.Local.PhysicalReindex
open WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent
open WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets WP.V5.Local.PhysicalCosets
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Source W.2's carrier algebra on the SAME actual normalized support:
every lift stabilizer is root-closed, intrinsic/ambient primitivity agree,
and it is self-normalizing; any positive-order tuple with this full
physical support has exactly one actual reference-stabilizer coset.
Full support is the literal physical equality, not a newly supplied source
field. No equality of the tuple subgroup with the carrier group is claimed. -/
theorem full_source_carrier_algebra
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (P : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (s : SupportCluster B hc h W D) :
    (∀ (z : ℍ), z ∈ liftedInterior B hc h W D P s →
      (∀ (b : Deck (sourceGroup B.surface h)) (m : ℕ), 0 < m →
        b^m ∈ liftedSupportStabilizer B hc h W D P s z →
        b ∈ liftedSupportStabilizer B hc h W D P s z) ∧
      (∀ b : liftedSupportStabilizer B hc h W D P s z,
        RootClosed.Primitive b ↔ IsPrimitiveIn (sourceGroup B.surface h).val.group
          ((b : Deck (sourceGroup B.surface h)) : PSL2)) ∧
      Subgroup.normalizer (liftedSupportStabilizer B hc h W D P s z) =
        liftedSupportStabilizer B hc h W D P s z) ∧
    (∀ (j : ℕ), 1 ≤ j → ∀ (a : PrimitiveDeckTuple (sourceGroup B.surface h) j),
      a ∈ ambientPhysicalTupleSubset B hc h P (filledInterior B hc h W D P s) j →
      ∃! q : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D P s,
        ∀ i, (q.out : PSL2)⁻¹*(a.val i : PSL2)*(q.out : PSL2) ∈
          subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) := by
  constructor
  · intro z hz
    exact ⟨RootClosed.lifted_filled_stabilizer_root_closed B hc h W D P s z hz,
      RootClosed.lifted_filled_primitive_iff_ambient_psl B hc h W D P s z hz,
      actual_lifted_stabilizer_self_normalizing B hc h W D P l s z hz⟩
  · intro j _hj a ha
    exact ambient_physical_coset_exists_unique B hc h W D P l s a ha

end WP.V5.Stage1.CarrierNormalizer
