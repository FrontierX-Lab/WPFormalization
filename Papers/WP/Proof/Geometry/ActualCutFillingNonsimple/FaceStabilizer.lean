import Papers.WP.Proof.Geometry.ActualFiniteCutCusp.FullOrbit
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.CyclicImage
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Every complement face of literal FullFilling has a cyclic TRUE
upstairs stabilizer in the complete cut-group quotient. This applies to
ANY actual finite cut and does not assume finite area of that full quotient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set _root_.Topology
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.CutFillingNonsimple
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortFullFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.CyclicFaces WP.V5.FiniteCutCusp
variable (Delta:Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (hf:OrbitSurface.area Delta univ≠⊤) (F:Finset (Classes.Primitive Delta))
  (hs:∀a∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta a).axis)
    (Ico 0 (Classes.length Delta a)))
  (hd:∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace Delta a) (Classes.trace Delta b))
  (z:ℍ) (hz:z∈cutOpen Delta F)

/-- The disk case is contractible, so its actual inclusion-monodromy
image is cyclic (indeed trivial), with no artificial face classification. -/
theorem disk_stabilizer_cyclic (Gamma:Subgroup SL(2,ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (U:Set (OrbitSurface Gamma)) (e:U≃ₜℂ)
    (x:ℍ) (hx:OrbitSurface.projection Gamma x∈U) :
    IsCyclic (MulAction.stabilizer Gamma
      (connectedComponentIn (OrbitSurface.projection Gamma ⁻¹' U) x)) :=by
  let :ContractibleSpace U:=e.contractibleSpace
  let :LocallyPathConnectedSpace U:=e.symm.locallyPathConnectedSpace
  let :SimplyConnectedSpace U:=SimplyConnectedSpace.ofContractible U
  let :IsCyclic (FundamentalGroup U ⟨OrbitSurface.projection Gamma x,hx⟩):=inferInstance
  obtain ⟨g,hg⟩:=subregionDeckGroup_eq_zpowers_of_cyclic_pi1 Gamma U x hx
  exact (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mpr
    ⟨g,((subregionDeckGroup_eq_connected_stabilizer Gamma U x hx).symm.trans hg).symm⟩

/-- On the SAME literal cut core, the actual FullFilling definition
supplies exactly the disk/physical-boundary/proper-cusp alternatives used
here. The actual core inclusion is an isometry, not a chosen face decoder. -/
theorem fullFilling_face_stabilizer_cyclic
    (alpha:((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).curves.Primitive)
    (R:BoundaryRealization (OriginalBD.borderedGeometry Delta F z hz hf hs hd))
    (hFill:FullFilling (OriginalBD.borderedGeometry Delta F z hz hf hs hd) R alpha)
    (p:((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).surface.Point)
    (hp:p∉((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).curves.trace alpha)
    (x:ℍ)
    (hx:OrbitSurface.projection (pieceGroup Delta F z) x∈
      fullOrbit Delta hf F hs hd z hz ''
        curveComplementComponent (OriginalBD.borderedGeometry Delta F z hz hf hs hd) alpha p) :
    IsCyclic (MulAction.stabilizer (pieceGroup Delta F z)
      (connectedComponentIn (OrbitSurface.projection (pieceGroup Delta F z) ⁻¹'
        (fullOrbit Delta hf F hs hd z hz ''
          curveComplementComponent (OriginalBD.borderedGeometry Delta F z hz hf hs hd) alpha p)) x)) :=by
  let C:=curveComplementComponent (OriginalBD.borderedGeometry Delta F z hz hf hs hd) alpha p
  let eJ: C≃ₜ(fullOrbit Delta hf F hs hd z hz '' C):=
    (fullOrbit_isometry Delta hf F hs hd z hz).isEmbedding.homeomorphImage C
  rcases hFill p hp with hD|hB|hC
  · obtain ⟨e⟩:=hD
    exact disk_stabilizer_cyclic (pieceGroup Delta F z) _ (eJ.symm.trans e) x hx
  · obtain ⟨j,e,_⟩:=hB
    obtain ⟨g,hg⟩:=connected_stabilizer_eq_zpowers_of_boundary_cylinder
      (pieceGroup Delta F z) _ (e.trans eJ) x hx
    exact (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mpr ⟨g,hg.symm⟩
  · obtain ⟨⟨e⟩,_⟩:=hC
    obtain ⟨g,hg⟩:=connected_stabilizer_eq_zpowers_of_cylinder
      (pieceGroup Delta F z) _ (e.trans eJ) x hx
    exact (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mpr ⟨g,hg.symm⟩

end WP.V5.CutFillingNonsimple
