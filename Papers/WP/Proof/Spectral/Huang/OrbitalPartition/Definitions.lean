import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.External.PantsFamilyUniqueness
import Papers.WP.Proof.External.ShortIntrinsicBoundaryGeometry
import Papers.WP.Proof.Geometry.CoherentSL.Source
import Papers.WP.Proof.Spectral.Huang.PrimitiveCarrierSource.Geometry

/-! Literal same-WP-source parameter data for a normalized carrier.
No orbital estimate, support assignment, count or integration law is a field. -/
noncomputable section
set_option autoImplicit false
universe u v w uB vB
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.OrbitalPartition
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.PantsCluster WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Stage1.CarrierSourceExistence

variable {Ppsi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Ppsi}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {B0:SourceBundle A hcA}

/-- Actual marked holonomy data, with physical zero cusp labels and
positive boundary slots. No k>0 or planar restriction is imposed. -/
structure MarkedCarrierPoint (W0:ClassicalWPSource B0) where
  genus : ℕ
  cusps : ℕ
  slots : ℕ
  stable : WP.Stable genus (cusps+slots)
  lengths : Fin slots→ℝ
  positive : ∀i,0<lengths i
  representation : MarkedRepresentation (W0.typeData genus (cusps+slots) stable).referencePeripheral
    (carrierBoundaryLengths cusps lengths)

/-- The same original G moduli point's M realization, through the exact
Source9 slice equivalence. This is a genuine function, not a free decoder. -/
def MarkedCarrierPoint.surface {W0:ClassicalWPSource B0}
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (p:MarkedCarrierPoint W0) : HuangBorderedSurface.{u,w} p.genus p.cusps p.slots p.lengths :=
  nativeAt Slices M p.genus p.cusps p.slots p.stable p.lengths p.positive p.representation

/-- Pure physical same-carrier/source identification. This is a target
property which the pointwise theorem PRODUCES, not a supplied source field.
It has no AH identity, count, estimate, Borel choice or WP integration law. -/
def CarrierPointAt (B:BorderedGeometry.{u,w}) (Y:Set B.surface.Point)
    {W0:ClassicalWPSource B0} (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (p:MarkedCarrierPoint W0) : Prop :=
  ∃(S:HuangBorderedSurface.{u,w} p.genus p.cusps p.slots p.lengths)
    (Z:IntrinsicPiece B) (_RG:IntrinsicRegionData B Z) (_BD:IntrinsicBoundaryData B Z)
    (C:CoreCoordinateRealization S.model.surface (markedImage p.representation)),
    S.model=Z.model ∧ HEq S.boundary Z.boundary ∧
    Z.point '' intrinsicInterior Z.model=Y ∧ C.coordinate=1 ∧
    (∀q∈Z.model.surface.domain,Z.point (Z.model.surface.project q)=B.surface.project q) ∧
    ∃e:PantsIsometry S.model (p.surface Slices M).model,
      MeasurePreserving e.point S.model.surface.area (p.surface Slices M).model.surface.area ∧
      (∀q∈S.model.surface.domain,e.point (S.model.surface.project q)=
        (p.surface Slices M).model.surface.project (pslToIsometryHom
          ((N.core p.genus p.cusps p.slots p.stable p.lengths p.positive p.representation).coordinate*
            C.coordinate⁻¹) q)) ∧
      (∀i,e.primitive (S.boundary.curve (S.boundaryIndex i))=
        (p.surface Slices M).boundary.curve ((p.surface Slices M).boundaryIndex i))

/-- Original nonsimple primitive statistic, including EVERY positive
repetition at the physical cutoff and both orientations' length/sinh factor. -/
def nonsimpleOrbital (B:BorderedGeometry.{uB,vB}) (f:ℝ→ℝ) (T:ℝ) : ℝ :=
  ∑gamma∈(B.curves.short T).filter (fun gamma=>¬SimpleTrace B gamma),
    ∑nu∈Finset.Icc 1 ⌊T/B.curves.length gamma⌋₊,
      B.curves.length gamma*f (nu*B.curves.length gamma)/Real.sinh (nu*B.curves.length gamma/2)

end WP.V5.OrbitalPartition
