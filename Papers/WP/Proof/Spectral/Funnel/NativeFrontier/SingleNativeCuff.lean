import Papers.WP.Proof.Spectral.Funnel.NativeFrontier.NativeCoreFrontier
import Papers.WP.Proof.Spectral.Funnel.NativeSLPrimitive.NativeCoreSLOrbital
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

/-! A native one-cuff boundary realization identifies the ENTIRE actual
core frontier with the trace of ONE actual primitive class, preserving its
physical length. No source filling property is introduced. -/
noncomputable section
set_option autoImplicit false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.NativeCoreFrontierProof
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.ConvexDomain PrimitiveAxisBridge
open WP.V5.Spectral WP.V5.Spectral.NativeSLPrimitiveProof

lemma single_cuff_trace {h a : ℕ} {x : Fin 1→ℝ} (B : HuangBorderedSurface.{u,v} h a 1 x) :
    B.model.curves.trace (B.boundary.curve (B.boundaryIndex 0))=intrinsicBoundary B.model := by
  rw [←B.boundary.cover]
  ext p
  constructor
  · intro hp
    exact mem_iUnion.mpr ⟨B.boundaryIndex 0,hp⟩
  · intro hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    have he : j=B.boundaryIndex 0 := by
      apply B.boundaryIndex.symm.injective
      rw [B.boundaryIndex.symm_apply_apply]
      exact Subsingleton.elim _ _
    rwa [he] at hj

variable {h a : ℕ} {x : Fin 1→ℝ} (B : HuangBorderedSurface.{u,v} h a 1 x)
    {Gamma Lambda : SurfaceGroup} (CS : CoreCoordinateRealization B.model.surface Gamma)
    (C : PSL2) (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group) [IsCancelSMul l.group ℍ]

def actualSingleCuff : Classes.Primitive l.group :=
  nativePrimitiveSLEquiv B.model.curves CS C hC l (B.boundary.curve (B.boundaryIndex 0))

lemma actualSingleCuff_length : Classes.length l.group (actualSingleCuff B CS C hC l)=x 0 :=
  (nativePrimitiveSLEquiv_length B.model.curves CS C hC l _).trans (B.length_eq 0)

lemma actualSingleCuff_trace_frontier : Classes.trace l.group (actualSingleCuff B CS C hC l)=
    frontier (imageDomain l.group (CoreCover.coreDomain Lambda.val.group)) := by
  change Classes.trace l.group (nativePrimitiveSLEquiv B.model.curves CS C hC l
    (B.boundary.curve (B.boundaryIndex 0)))=_
  rw [nativePrimitiveSLEquiv_trace,single_cuff_trace]
  exact nativeCoreSLPoint_frontier_image CS C hC l

/-- A complete frontier trace makes every genuine boundary primitive the
same class. This uses actual boundary-line geometry, not a numerical count. -/
lemma boundary_class_eq_of_full_trace (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta]
    [IsCancelSMul Delta ℍ] (K : Set ℍ) (hi : Invariant Delta K)
    (hgeo : LocallyGeodesicBoundary K) (c : Classes.Primitive Delta)
    (hc : Classes.trace Delta c=frontier (imageDomain Delta K))
    (d : WP.Geometry.HyperbolicModel.ConvexDomain.BoundaryPrimitiveClass Delta K) : d.val=c := by
  rw [←Classes.class_representative Delta d.val,←Classes.class_representative Delta c]
  apply WP.Geometry.HyperbolicModel.ConvexDomain.boundary_axes_same_class Delta K hi hgeo
  · intro z hz
    rw [←preimage_frontier Delta K hi]
    exact d.property ⟨z,hz,rfl⟩
  · intro z hz
    rw [←preimage_frontier Delta K hi,←hc]
    exact ⟨z,hz,rfl⟩
  · let z := (Classes.representative Delta d.val).axis 0
    refine ⟨WP.Geometry.HyperbolicModel.OrbitSurface.projection Delta z,
      ⟨z,mem_range_self 0,rfl⟩,?_⟩
    change WP.Geometry.HyperbolicModel.OrbitSurface.projection Delta z∈Classes.trace Delta c
    rw [hc]
    exact d.property ⟨z,mem_range_self 0,rfl⟩

lemma boundary_class_card_one_of_full_trace (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta]
    [IsCancelSMul Delta ℍ] (K : Set ℍ) (hi : Invariant Delta K)
    (hgeo : LocallyGeodesicBoundary K) (c : Classes.Primitive Delta)
    (hc : Classes.trace Delta c=frontier (imageDomain Delta K)) :
    Nat.card (WP.Geometry.HyperbolicModel.ConvexDomain.BoundaryPrimitiveClass Delta K)=1 := by
  let e : WP.Geometry.HyperbolicModel.ConvexDomain.BoundaryPrimitiveClass Delta K :=
    ⟨c,fun _ h=>hc ▸ h⟩
  let : Unique (WP.Geometry.HyperbolicModel.ConvexDomain.BoundaryPrimitiveClass Delta K) :=
    ⟨⟨e⟩,fun d=>Subtype.ext (boundary_class_eq_of_full_trace Delta K hi hgeo c hc d)⟩
  exact Nat.card_unique

end WP.V5.Spectral.NativeCoreFrontierProof
