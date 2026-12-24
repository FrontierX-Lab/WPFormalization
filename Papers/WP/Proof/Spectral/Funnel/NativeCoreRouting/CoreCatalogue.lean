import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.IntrinsicPieceModel
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.SurfaceBoundaryTransport

/-! OWN full catalogue and point routing for the original literal seam core.
The actual subgroup/domain identities are proved upstream; no primitive or
point identification, filling conclusion, or numerical-type surrogate is a
new source premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Spectral.NativeCoreRouting
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.External.HyperbolicPacking WP.V5.Stage1
open WP.V5.Spectral.NativePantsBoundaryProof

def classesCast {Gamma Lambda : Subgroup SL(2,ℝ)} (h : Gamma=Lambda) :
    Classes.Primitive Gamma ≃ Classes.Primitive Lambda :=
  Equiv.cast (congrArg Classes.Primitive h)

lemma classesCast_length {Gamma Lambda : Subgroup SL(2,ℝ)} (h : Gamma=Lambda)
    (a : Classes.Primitive Gamma) :
    Classes.length Lambda (classesCast h a)=Classes.length Gamma a := by
  cases h
  rfl

lemma classesCast_axis {Gamma Lambda : Subgroup SL(2,ℝ)} (h : Gamma=Lambda)
    (a : Classes.Primitive Gamma) :
    (Classes.representative Lambda (classesCast h a)).axis=
      (Classes.representative Gamma a).axis := by
  cases h
  rfl

variable (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (K : Set ℍ) (hi : Invariant Gamma K) (hc : IsClosed K)
    (hconv : GeodesicallyConvex K) (hgeo : LocallyGeodesicBoundary K)
    (o : ℍ) (ho : o ∈ interior K) (hB : IsCompact (boundary Gamma K))
    (hf : OrbitSurface.area Gamma (imageDomain Gamma K)≠⊤)

def corePrimitiveSLEquiv : ((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).curves.Primitive ≃ Classes.Primitive Gamma :=
  classesCast (CoreDoubleSeam.pieceGroup_eq Gamma K hi hc hconv hgeo o ho hB)

lemma corePrimitiveSLEquiv_length (a : ((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).curves.Primitive) :
    Classes.length Gamma (corePrimitiveSLEquiv Gamma K hi hc hconv hgeo o ho hB hf a)=
      ((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).curves.length a :=
  classesCast_length _ a

lemma corePrimitiveSLEquiv_axis (a : ((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).curves.Primitive) :
    (Classes.representative Gamma (corePrimitiveSLEquiv Gamma K hi hc hconv hgeo o ho hB hf a)).axis=
      (((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).curves.representative a).axis :=
  classesCast_axis _ a


end WP.V5.Spectral.NativeCoreRouting
