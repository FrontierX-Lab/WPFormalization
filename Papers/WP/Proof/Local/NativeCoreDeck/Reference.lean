import Papers.WP.Proof.Local.NativeCoreDeck.FiniteCut
import Papers.WP.Proof.Local.CoreSL.ReferenceBoundary
import Papers.WP.Proof.Local.CoreEndsDictionary.LegacyInstances

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.NativeCoreDeck
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding WP.V5.Local.SupportCut
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.V5.Local.CoreSL

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)
  (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
  (hs : let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D SP l,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)))
  (hd : let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c ≠ d →
      Disjoint (Classes.trace l.group c) (Classes.trace l.group d))

/-- The SAME actual finite cut-core quotient, with geometry proofs explicit
so no classical choice or admission is hidden in the definition. -/
def referenceNativeSurface : QuotientSurface.{0} := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  exact FiniteCut.finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l)
    (fullCutSL B hc h W D SP l) hs hd (referencePoint B hc h W D SP s) hz

/-- Its effective PSL deck subgroup is EXACTLY the previously independently
fixed actual Href, using the SAME inherited coherent matrices/signs. -/
theorem reference_native_sourceDeck :
    sourceDeck (referenceNativeSurface B hc h W D SP l s hz hs hd)=
      subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s) := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  exact finite_cut_sourceDeck l.group (source_lift_finite_area B.surface hc l)
    (fullCutSL B hc h W D SP l) hs hd (referencePoint B hc h W D SP s) hz
    _ (referenceLiftSL B hc h W D SP l s) (reference_group_eq B hc h W D SP l s)

/-- Discrete TF regularity of the actual finite core is a derived output,
not a separate unrelated deck/geometry hypothesis. -/
theorem reference_native_regularity :
    DeckRegularity (referenceNativeSurface B hc h W D SP l s hz hs hd) := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  exact finite_cut_regularity l.group (source_lift_finite_area B.surface hc l)
    (fullCutSL B hc h W D SP l) hs hd (referencePoint B hc h W D SP s) hz
    (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (referenceLiftSL B hc h W D SP l s) (reference_group_eq B hc h W D SP l s)

/-- The native source domain is the SAME literal Nielsen core, rather than
all H². This keeps finite core area separate from the complete funnel cover. -/
theorem reference_native_domain :
    (referenceNativeSurface B hc h W D SP l s hz hs hd).domain=
      CoreCover.coreDomain (subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  exact reference_core_eq B hc h W D SP l s

end WP.V5.Local.NativeCoreDeck
