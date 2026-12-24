import Papers.WP.Proof.Local.CoreEndsDictionary.ReferenceCounts
import Papers.WP.Proof.Topology.ActualFiniteCutPhysicalPrimitiveBoundary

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
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)

/-- The fixed ACTUAL native-cut topological genus; its geometry witnesses are
explicit proof arguments, not classical choices hidden in a definition. -/
def referenceNativeGenus
    (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
    (hs : let := source_lift_free B.surface l
      ∀ c ∈ fullCutSL B hc h W D SP l,
        InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
          (Ico 0 (Classes.length l.group c)))
    (hd : let := source_lift_free B.surface l
      ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c ≠ d →
        Disjoint (Classes.trace l.group c) (Classes.trace l.group d)) : ℕ := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  exact FiniteCut.OriginalBD.geometricGenus l.group (fullCutSL B hc h W D SP l)
    (referencePoint B hc h W D SP s) hz (source_lift_finite_area B.surface hc l) hs hd

/-- The FN zero-reference type is stable for its REAL geometric genus and
its actual cusp/formal-boundary counts. There is no arbitrary κ or count field. -/
theorem referenceNativeGenus_stable
    (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
    (hs : let := source_lift_free B.surface l
      ∀ c ∈ fullCutSL B hc h W D SP l,
        InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
          (Ico 0 (Classes.length l.group c)))
    (hd : let := source_lift_free B.surface l
      ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c ≠ d →
        Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n) {k : ℕ}
    (bd : BoundarySystem (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) k) :
    WP.Stable (referenceNativeGenus B hc h W D SP l s hz hs hd)
      (referenceCuspCount B hc h W D SP P s+k) := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  have hg := FiniteCut.OriginalBD.geometric_stability l.group (fullCutSL B hc h W D SP l)
    (referencePoint B hc h W D SP s) hz (source_lift_finite_area B.surface hc l) hs hd
  rw [reference_cusp_count B hc h W D SP l s P,reference_boundary_count B hc h W D SP l s bd] at hg
  simpa only [WP.Stable,referenceNativeGenus,Nat.add_assoc] using hg

end WP.V5.Local.CoreEndsDictionary
