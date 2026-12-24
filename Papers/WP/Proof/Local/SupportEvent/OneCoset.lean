import Papers.WP.Proof.Local.SupportEvent.Inverse
import Papers.WP.Proof.Local.TupleTransport.ActualSum

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical ENNReal
namespace WP.V5.Local.SupportEvent
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.CosetUnfolding WP.V5.Local.SupportCosets
open WP.V5.Local.FixedTuple WP.V5.Local.TupleTransport WP.V5.Local.SupportEquivalence
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Exact ONE-coset spatial count identity with the ORIGINAL AMBIENT
physical-support event on the RHS. All primitive orientations/parabolics,
original window and full frame-read test are retained. Actual reference root
closure is discharged internally. The outer sum still needs existence and
unique-coset reindexing; no WP/Mirzakhani identity is asserted here. -/
theorem physical_support_one_coset_sum (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (W : Finset PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h W D) (R : ℝ) (j : ℕ)
    (g : Deck (sourceGroup B.surface h)) (x : PSL2) (f : (Fin j → PSL2) → ℝ≥0∞) :
    tupleSum (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
      R j (ambientSupportSubset B hc h W D SP s j) f ((g : PSL2)⁻¹*x)=
      ∑' a : {a : PrimitiveDeckTuple (sourceGroup B.surface h) j // ∀ i,
        (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2) ∈
          subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)},
        if a.val ∈ ambientPhysicalTupleSubset B hc h SP
            (WP.V5.Local.FilledComponent.filledInterior B hc h W D SP s) j then
          (windowFrames (sourceGroup B.surface h) R j a.val).indicator
            (fun y => f (readTuple (sourceGroup B.surface h) j y a.val)) x else 0 := by
  rw [reference_support_tupleSum_reindex B hc h W D SP s R j g x f]
  apply tsum_congr
  intro a
  rw [inverse_local_support_iff_ambient]

end WP.V5.Local.SupportEvent
