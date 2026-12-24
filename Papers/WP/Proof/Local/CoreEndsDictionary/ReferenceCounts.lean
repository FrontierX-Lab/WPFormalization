import Papers.WP.Proof.Local.CoreEndsDictionary.CuspClasses
import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryCount
import Papers.WP.Proof.Local.CuspLabels.Reference
import Papers.WP.Proof.Local.CoreSL.NativeCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreEndsDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BasedCarrier WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding WP.V5.Local.CuspLabels
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.Local.CoreMarking
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)

/-- Native actual cut cusps are exactly the ORIGINAL labelled ambient cusps
whose conjugates lie in Href; the count identity is a conclusion. -/
theorem reference_cusp_count {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    Nat.card (ParabolicCuspClass (FiniteCut.pieceGroup l.group (fullCutSL B hc h W D SP l)
      (referencePoint B hc h W D SP s)))=referenceCuspCount B hc h W D SP P s := by
  dsimp only
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let Gamma := subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)
  let lH := referenceLiftSL B hc h W D SP l s
  let := lift_discrete (Deck Gamma) lH
  let := native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let := lift_free (Deck Gamma) lH
  obtain ⟨Q,_hQ⟩ := exists_reference_peripheral B hc h W D SP P s
  have he := cusp_count_eq Gamma lH Q
  change Nat.card (ParabolicCuspClass (referenceLiftSL B hc h W D SP l s).group)=_ at he
  rw [reference_group_eq] at he
  exact he

/-- The native cut boundary count equals the complete ACTUAL Href boundary
system's cardinality, with no ambient-shadow or numeric-tag identification. -/
theorem reference_boundary_count {k : ℕ}
    (bd : BoundarySystem (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) k) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    Nat.card (ConnectedComponents (ConvexDomain.boundary
      (FiniteCut.pieceGroup l.group (fullCutSL B hc h W D SP l) (referencePoint B hc h W D SP s))
      (FiniteCut.pieceDomain l.group (fullCutSL B hc h W D SP l) (referencePoint B hc h W D SP s))))=k := by
  dsimp only
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  rw [←reference_group_eq B hc h W D SP l s,reference_core_eq B hc h W D SP l s]
  exact boundary_count_eq
    (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (referenceLiftSL B hc h W D SP l s) bd

end WP.V5.Local.CoreEndsDictionary
