import Papers.WP.Proof.Local.BorderedSource.CoreCoordinates
import Papers.WP.Proof.Geometry.ActualConvexDomainQuotientSurface
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! The canonical SL/PSL quotient map restricted to the SAME literal core.
No finite area of the complete funnel quotient is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.NativeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Joint WP.Geometry.HyperbolicModel
variable (Gamma:SurfaceGroup) (l:SL2Lift Gamma.val.group)
  (hGamma:QuotientGeometrySpecification Gamma) (C:Set ℍ)
  (hCore:C=CoreCover.coreDomain Gamma.val.group)

include hCore

lemma lift_image_domain :
    liftForward Gamma l '' ConvexDomain.imageDomain l.group C=BorderedWP.convexCoreRegion Gamma := by
  rw [ConvexDomain.imageDomain,Set.image_image,hCore]
  rfl

lemma lift_mem_core (x:OrbitSurface l.group) :
    liftForward Gamma l x∈BorderedWP.convexCoreRegion Gamma ↔ x∈ConvexDomain.imageDomain l.group C := by
  rw [←lift_image_domain Gamma l C hCore]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (liftForward_bijective Gamma l).1 he ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

variable [DiscreteTopology l.group]

def coreForwardIsometry :
    letI:=metricSpaceFromSpecification Gamma hGamma
    ConvexDomain.Space l.group C ≃ᵢ CorePoint Gamma := by
  letI:=metricSpaceFromSpecification Gamma hGamma
  let E:=liftIsometryEquiv Gamma l hGamma
  refine ⟨E.toEquiv.subtypeEquiv (fun x=>(lift_mem_core Gamma l C hCore x).symm),?_⟩
  intro x y
  exact E.isometry_toFun x.val y.val

@[simp] theorem coreForward_projection (z:ℍ) (hz:z∈C) :
    (coreForwardIsometry Gamma l hGamma C hCore
      (⟨OrbitSurface.projection l.group z,⟨z,hz,rfl⟩⟩:ConvexDomain.Space l.group C)).val=
      Representation.projection Gamma z := rfl

/-- This uses the ORIGINAL Borel structures directly, independently of the
metric installed inside the isometry witness. -/
def coreForwardMeasurableEquiv : ConvexDomain.Space l.group C ≃ᵐ CorePoint Gamma := by
  letI:=metricSpaceFromSpecification Gamma hGamma
  refine { toEquiv := (coreForwardIsometry Gamma l hGamma C hCore).toEquiv
           measurable_toFun := ?_
           measurable_invFun := ?_ }
  · exact ((liftForward_measurable Gamma l).comp measurable_subtype_coe).subtype_mk
  · exact ((liftHomeomorph Gamma l).symm.measurable.comp measurable_subtype_coe).subtype_mk

variable [IsCancelSMul l.group ℍ]

/-- Full core-area transport follows from the actual quotient-area map,
not from Gauss--Bonnet totals or a metric-only inference. -/
theorem coreForward_measurePreserving
    (hInv:ConvexDomain.Invariant l.group C) (hClosed:IsClosed C) :
    MeasurePreserving (coreForwardIsometry Gamma l hGamma C hCore)
      (ConvexDomain.canonicalArea l.group C) (coreArea Gamma) := by
  have hmC:MeasurableSet (BorderedWP.convexCoreRegion Gamma):=by
    rw [←lift_image_domain Gamma l C hCore]
    exact (liftHomeomorph Gamma l).measurableEmbedding.measurableSet_image.mpr
      (ConvexDomain.imageDomain_closed l.group C hInv hClosed).measurableSet
  have hmD:MeasurableSet (ConvexDomain.imageDomain l.group C):=
    (ConvexDomain.imageDomain_closed l.group C hInv hClosed).measurableSet
  have he:Measurable (coreForwardIsometry Gamma l hGamma C hCore):=
    (coreForwardMeasurableEquiv Gamma l hGamma C hCore).measurable
  refine ⟨he,?_⟩
  apply (MeasurableEmbedding.subtype_coe hmC).map_injective
  rw [Measure.map_map measurable_subtype_coe he,coreArea_map Gamma hmC]
  have hMP:=((liftForward_measurePreserving Gamma l hGamma).restrict_image_emb
    (liftHomeomorph Gamma l).measurableEmbedding (ConvexDomain.imageDomain l.group C)).comp
      (measurePreserving_subtype_coe (μa:=OrbitSurface.area l.group) hmD)
  rw [lift_image_domain Gamma l C hCore] at hMP
  exact hMP.map_eq
end WP.V5.NativeCoordinates
