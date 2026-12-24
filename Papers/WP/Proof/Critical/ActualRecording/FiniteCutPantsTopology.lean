import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.ActualCorePantsTopology

/-! Genuine finite-cut geometric type recognition. Labels imply topology
only for this actual OriginalBD factory, with its proved genus semantics. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.NonPantsTypes
open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.PantsCluster
open WP.V5.Spectral.NativePantsBoundaryProof

theorem actual_finitecut_hasPantsTopology (Delta : Subgroup SL(2,ℝ))
    [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z ∈ cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ ≠ ⊤)
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (hg : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).genus=0)
    (hn : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).cusps=2)
    (hb : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).boundaries=1) :
    HasPantsTopology (OriginalBD.borderedGeometry Delta F z hz hf hs hd) := by
  obtain ⟨physical,E,hboundary⟩ := actual_finitecut_pants_boundary_chart Delta F z hz hf hs hd hg hn hb
  exact (hasPantsTopology_iff_retainedChart _ physical E hboundary).mpr
    (WP.Topology.Classical.retained_standard_pants_boundary_chart physical)

end WP.V5.Stage1.NonPantsTypes
