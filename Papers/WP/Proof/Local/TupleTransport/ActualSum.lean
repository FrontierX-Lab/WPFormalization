import Papers.WP.Proof.Local.TupleTransport.Reference
import Papers.WP.Proof.Local.SupportEquivalence.Subset

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical ENNReal
namespace WP.V5.Local.TupleTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CosetUnfolding WP.V5.Local.SupportCosets WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FixedTuple WP.V5.Local.SupportEquivalence
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Exact ONE-coset reindex for the SAME actual physical-support observable,
original ordered primitive tuples and unchanged frame/window test. Actual
reference root closure is proved internally, not a new premise. The inverse
support test is retained explicitly: summing/removing all ambient cosets is
a separate still-open outer-carrier reindexing step. -/
theorem reference_support_tupleSum_reindex (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (s : SupportCluster B hc h W D)
    (R : ℝ) (j : ℕ) (g : Deck (sourceGroup B.surface h)) (x : PSL2)
    (f : (Fin j → PSL2) → ℝ≥0∞) :
    let Gamma := sourceGroup B.surface h
    let H := referenceStabilizer B hc h W D SP s
    let hRoot := RootClosed.reference_stabilizer_root_closed B hc h W D SP s
    let e := conjugatedSubgroupTupleEquiv Gamma H hRoot j g
    tupleSum (subgroupSurface Gamma H) R j (ambientSupportSubset B hc h W D SP s j) f ((g : PSL2)⁻¹*x)=
      ∑' a : {a : PrimitiveDeckTuple Gamma j //
        ∀ i, (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2) ∈ subgroupPSL Gamma H},
        if e.symm a ∈ ambientSupportSubset B hc h W D SP s j then
          (windowFrames Gamma R j a.val).indicator (fun y => f (readTuple Gamma j y a.val)) x else 0 := by
  dsimp only
  exact tupleSum_conjugated_subgroup _ _ (RootClosed.reference_stabilizer_root_closed B hc h W D SP s)
    R j g x (ambientSupportSubset B hc h W D SP s j) f

end WP.V5.Local.TupleTransport
