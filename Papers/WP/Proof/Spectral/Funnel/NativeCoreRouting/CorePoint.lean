import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.CoreCatalogue

/-! OWN full catalogue and point routing for the original literal seam core.
The actual subgroup/domain identities are proved upstream; no primitive or
point identification, filling conclusion, or numerical-type surrogate is a
new source premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Spectral.NativeCoreRouting
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.External.HyperbolicPacking WP.V5.Stage1
open WP.V5.Spectral.NativePantsBoundaryProof

def orbitGroupCast {Gamma Lambda : Subgroup SL(2,ℝ)} (h : Gamma=Lambda) :
    OrbitSurface Gamma ≃ₜ OrbitSurface Lambda := by
  cases h
  exact Homeomorph.refl _

def spaceGroupDomainCast {Gamma Lambda : Subgroup SL(2,ℝ)} {D E : Set ℍ}
    (hG : Gamma=Lambda) (hD : D=E) : Space Gamma D ≃ₜ Space Lambda E := by
  cases hG
  cases hD
  exact Homeomorph.refl _

lemma spaceGroupDomainCast_val {Gamma Lambda : Subgroup SL(2,ℝ)} {D E : Set ℍ}
    (hG : Gamma=Lambda) (hD : D=E) (p : Space Gamma D) :
    (spaceGroupDomainCast hG hD p).val=orbitGroupCast hG p.val := by
  cases hG
  cases hD
  rfl

lemma orbitGroupCast_project {Gamma Lambda : Subgroup SL(2,ℝ)}
    (hG : Gamma=Lambda) (z : ℍ) :
    orbitGroupCast hG (OrbitSurface.projection Gamma z)=OrbitSurface.projection Lambda z := by
  cases hG
  rfl

lemma spaceGroupDomainCast_boundary {Gamma Lambda : Subgroup SL(2,ℝ)} {D E : Set ℍ}
    (hG : Gamma=Lambda) (hD : D=E) (p : Space Gamma D) :
    p∈boundary Gamma D ↔ spaceGroupDomainCast hG hD p∈boundary Lambda E := by
  cases hG
  cases hD
  rfl

lemma geometry_trace_from_cover {S : QuotientSurface.{u}}
    (A : PrimitiveGeometry.{u,v} S) (Gamma : Subgroup SL(2,ℝ))
    (p : S.Point→OrbitSurface Gamma) (e : A.Primitive≃Classes.Primitive Gamma)
    (hp : ∀ z∈S.domain,p (S.project z)=OrbitSurface.projection Gamma z)
    (he : ∀ a,(Classes.representative Gamma (e a)).axis=(A.representative a).axis)
    (a : A.Primitive) : p '' A.trace a=Classes.trace Gamma (e a) := by
  change p '' (S.project '' range (A.representative a).axis)=_
  rw [image_image]
  rw [show Classes.trace Gamma (e a)=
    OrbitSurface.projection Gamma '' range (A.representative a).axis by rw [←he a];rfl]
  apply Set.image_congr
  rintro z ⟨t,rfl⟩
  exact hp _ ((A.representative a).in_domain t)

variable (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (K : Set ℍ) (hi : Invariant Gamma K) (hc : IsClosed K)
    (hconv : GeodesicallyConvex K) (hgeo : LocallyGeodesicBoundary K)
    (o : ℍ) (ho : o ∈ interior K) (hB : IsCompact (boundary Gamma K))
    (hf : OrbitSurface.area Gamma (imageDomain Gamma K)≠⊤)

def originalCorePointHomeomorph : ((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).surface.Point ≃ₜ Space Gamma K :=
  spaceGroupDomainCast (CoreDoubleSeam.pieceGroup_eq Gamma K hi hc hconv hgeo o ho hB)
    (CoreDoubleSeam.pieceDomain_eq Gamma K hi hc hconv hgeo o ho hB)

lemma originalCorePoint_project (z : ℍ) (hz : z∈((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).surface.domain) :
    (originalCorePointHomeomorph Gamma K hi hc hconv hgeo o ho hB hf (((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).surface.project z)).val=
      OrbitSurface.projection Gamma z := by
  let E := wallEvenSL Gamma K o ho
  let := wallEvenSL_discrete Gamma K hi hc hconv hgeo o ho
  let := wallEvenSL_free Gamma K hi hc hconv hgeo o ho
  let F := CoreDoubleSeam.seamClasses Gamma K hi hc hconv hgeo o ho hB
  let hO := CoreDoubleSeam.interior_subset_cutOpen Gamma K hi hc hconv hgeo o ho hB ho
  let hE := CoreCatalogue.even_finite_area Gamma K hi hc hconv hgeo o ho hf
  let hS := CoreDoubleSeam.seamClasses_simple Gamma K hi hc hconv hgeo o ho hB
  let hD := CoreDoubleSeam.seamClasses_disjoint Gamma K hi hc hconv hgeo o ho hB
  unfold originalCorePointHomeomorph
  erw [spaceGroupDomainCast_val]
  change orbitGroupCast _ ((FiniteCut.finiteCutQuotientSurface E hE F hS hD o hO).project z).val=_
  rw [FiniteCut.finiteCutQuotientSurface_project_value E hE F hS hD o hO z hz,
    orbitGroupCast_project]

lemma originalCorePoint_trace (a : ((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).curves.Primitive) :
    Subtype.val '' (originalCorePointHomeomorph Gamma K hi hc hconv hgeo o ho hB hf ''
      ((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).curves.trace a)=
      Classes.trace Gamma (corePrimitiveSLEquiv Gamma K hi hc hconv hgeo o ho hB hf a) := by
  rw [image_image]
  exact geometry_trace_from_cover ((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).curves Gamma
    (fun p=>(originalCorePointHomeomorph Gamma K hi hc hconv hgeo o ho hB hf p).val)
    (corePrimitiveSLEquiv Gamma K hi hc hconv hgeo o ho hB hf)
    (originalCorePoint_project Gamma K hi hc hconv hgeo o ho hB hf)
    (corePrimitiveSLEquiv_axis Gamma K hi hc hconv hgeo o ho hB hf) a

lemma originalCorePoint_boundary (p : ((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)).surface.Point) :
    p∈WP.External.ShortFillingGeometry.intrinsicBoundary ((CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf)) ↔
      originalCorePointHomeomorph Gamma K hi hc hconv hgeo o ho hB hf p∈boundary Gamma K := by
  let E := wallEvenSL Gamma K o ho
  let := wallEvenSL_discrete Gamma K hi hc hconv hgeo o ho
  let := wallEvenSL_free Gamma K hi hc hconv hgeo o ho
  let F := CoreDoubleSeam.seamClasses Gamma K hi hc hconv hgeo o ho hB
  let hO := CoreDoubleSeam.interior_subset_cutOpen Gamma K hi hc hconv hgeo o ho hB ho
  let hE := CoreCatalogue.even_finite_area Gamma K hi hc hconv hgeo o ho hf
  let hS := CoreDoubleSeam.seamClasses_simple Gamma K hi hc hconv hgeo o ho hB
  let hD := CoreDoubleSeam.seamClasses_disjoint Gamma K hi hc hconv hgeo o ho hB
  erw [FiniteCut.IntrinsicBoundary.intrinsicBoundary_eq E F o hO hE hS hD]
  exact spaceGroupDomainCast_boundary _ _ p

end WP.V5.Spectral.NativeCoreRouting
