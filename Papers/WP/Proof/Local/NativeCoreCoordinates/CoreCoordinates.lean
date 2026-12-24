import Papers.WP.Proof.Local.NativeCoreCoordinates.RestrictedLift
import Papers.WP.Proof.Local.NativeCoreDeck.Generic

/-! Construct full CoreCoordinateRealization for the actual native convex
quotient. The point metric and full area are both derived, not assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.NativeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource WP.V5.Local.NativeCoreDeck WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving.Joint WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge WP.External.HyperbolicPacking

lemma deckGroup_eq_psl_map (Gamma:Subgroup PSL2) (l:SL2Lift Gamma) :
    DeckGroup l.group=Gamma.map pslToIsometryHom := by
  ext d
  constructor
  · rintro ⟨a,ha⟩
    exact Subgroup.mem_map.mpr ⟨l.equivalence a,(l.equivalence a).property,
      (lifted_deck_isometry Gamma l a).trans ha⟩
  · intro hd
    obtain ⟨g,hg,rfl⟩:=Subgroup.mem_map.mp hd
    refine ⟨l.equivalence.symm ⟨g,hg⟩,?_⟩
    rw [←lifted_deck_isometry]
    exact congrArg pslToIsometryHom (congrArg Subtype.val (l.equivalence.apply_symm_apply ⟨g,hg⟩))

variable (Gamma:SurfaceGroup) (l:SL2Lift Gamma.val.group)
  (hGamma:QuotientGeometrySpecification Gamma) (C:Set ℍ)
  (hCore:C=CoreCover.coreDomain Gamma.val.group)
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hInv:ConvexDomain.Invariant l.group C) (hClosed:IsClosed C)
  (hConv:ConvexDomain.GeodesicallyConvex C) (hInterior:(interior C).Nonempty)
  (hBoundary:ConvexDomain.LocallyGeodesicBoundary C)
  (hFinite:OrbitSurface.area l.group (ConvexDomain.imageDomain l.group C)≠⊤)

/-- SAME native quotient, pointwise covering coordinates and full area.
Only actual domain/group geometry enters; no WP, fibre, count or statistical
property is required or inserted as a field. -/
def actualCoreCoordinates : CoreCoordinateRealization
    (ConvexDomain.quotientSurface l.group C hInv hClosed hConv hInterior hBoundary hFinite) Gamma where
  geometry:=hGamma
  core_measurable:=by
    rw [←lift_image_domain Gamma l C hCore]
    exact (liftHomeomorph Gamma l).measurableEmbedding.measurableSet_image.mpr
      (ConvexDomain.imageDomain_closed l.group C hInv hClosed).measurableSet
  coordinate:=1
  group_eq:=by
    change DeckGroup l.group=(Gamma.val.group.map (MulAut.conj (1:PSL2)).toMonoidHom).map pslToIsometryHom
    have he:(MulAut.conj (1:PSL2)).toMonoidHom=MonoidHom.id PSL2:=by ext g;simp
    rw [he,Subgroup.map_id]
    exact deckGroup_eq_psl_map Gamma.val.group l
  domain_eq:=by
    simpa using hCore
  point:=(coreForwardMeasurableEquiv Gamma l hGamma C hCore).symm.toEquiv
  point_isometry:=by
    let :=metricSpaceFromSpecification Gamma hGamma
    exact (coreForwardIsometry Gamma l hGamma C hCore).symm.isometry_toFun
  point_projection:=by
    intro z hz
    simp only [one_smul]
    change (coreForwardMeasurableEquiv Gamma l hGamma C hCore).symm _=
      ConvexDomain.projection l.group C (ConvexDomain.basePoint C hInterior) z
    apply (coreForwardMeasurableEquiv Gamma l hGamma C hCore).injective
    rw [(coreForwardMeasurableEquiv Gamma l hGamma C hCore).apply_symm_apply]
    apply Subtype.ext
    change Representation.projection Gamma z=liftForward Gamma l
      (ConvexDomain.projection l.group C (ConvexDomain.basePoint C hInterior) z).val
    rw [ConvexDomain.projection_val_of_mem l.group C (ConvexDomain.basePoint C hInterior)
      z (hCore.symm ▸ hz)]
    rfl
  area_preserving:=by
    let :=metricSpaceFromSpecification Gamma hGamma
    exact MeasurePreserving.symm (coreForwardMeasurableEquiv Gamma l hGamma C hCore)
      (coreForward_measurePreserving Gamma l hGamma C hCore hInv hClosed)
end WP.V5.NativeCoordinates
