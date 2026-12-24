import Papers.WP.Proof.Local.FilledComponent.BasedCarrier

/-! Fixed reference lifts are chosen from proved nonempty genuine filled
interiors. Their actual deck stabilizers are then fixed, not freely supplied. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.SupportCosets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.FilledComponent WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

theorem filledInterior_nonempty (s : SupportCluster B hc h W D) :
    (filledInterior B hc h W D P s).Nonempty := by
  obtain ⟨g,hg⟩ := clusterCurves_nonempty B hc h W D s.val
  exact ⟨B.surface.project ((B.curves.representative g).axis 0),
    (clusterSupport B hc h W D P s.val s.property).contains g hg ⟨_,⟨0,rfl⟩,rfl⟩⟩

theorem liftedInterior_nonempty (s : SupportCluster B hc h W D) :
    (liftedInterior B hc h W D P s).Nonempty := by
  obtain ⟨p,hp⟩ := filledInterior_nonempty B hc h W D P s
  obtain ⟨z,_,he⟩ := B.surface.surjective_on_domain p
  refine ⟨z,?_⟩
  change B.surface.project z ∈ filledInterior B hc h W D P s
  rw [he]
  exact hp

def referencePoint (s : SupportCluster B hc h W D) : ℍ :=
  (liftedInterior_nonempty B hc h W D P s).choose

theorem referencePoint_mem (s : SupportCluster B hc h W D) :
    referencePoint B hc h W D P s ∈ liftedInterior B hc h W D P s :=
  (liftedInterior_nonempty B hc h W D P s).choose_spec

/-- Literal actual reference lift, before any cut-vertex description. -/
def referenceLift (s : SupportCluster B hc h W D) : Set ℍ :=
  connectedComponentIn (liftedInterior B hc h W D P s) (referencePoint B hc h W D P s)

def referenceStabilizer (s : SupportCluster B hc h W D) : Subgroup (Deck (sourceGroup B.surface h)) :=
  MulAction.stabilizer (Deck (sourceGroup B.surface h)) (referenceLift B hc h W D P s)

def referenceCosetEquiv (s : SupportCluster B hc h W D) :=
  MulAction.orbitEquivQuotientStabilizer (Deck (sourceGroup B.surface h)) (referenceLift B hc h W D P s)

/-- A cut-vertex representation takes its cut-membership PROOF as a parameter.
The completed geometric producer supplies that proof inside theorem bodies;
no admitted geometry is used to define the physical reference object. -/
def cutReferenceVertex (s : SupportCluster B hc h W D)
    (hCut : referencePoint B hc h W D P s ∈ cutOpen (sourceGroup B.surface h) (fullCutAxes B hc h W D P)) :
    Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P) :=
  ConnectedComponents.mk ⟨referencePoint B hc h W D P s,hCut⟩

theorem referencePoint_in_region (s : SupportCluster B hc h W D)
    (hCut : referencePoint B hc h W D P s ∈ cutOpen (sourceGroup B.surface h) (fullCutAxes B hc h W D P)) :
    referencePoint B hc h W D P s ∈ componentRegion (sourceGroup B.surface h)
      (fullCutAxes B hc h W D P) (cutReferenceVertex B hc h W D P s hCut) := ⟨hCut,rfl⟩

end WP.V5.Local.SupportCosets
