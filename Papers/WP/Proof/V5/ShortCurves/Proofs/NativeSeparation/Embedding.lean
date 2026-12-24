import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeSeparation.Width
import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeCyclic.MetricTube

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeSeparation
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set Metric
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.CollarExcursions WP.V5.Stage1.NativeCyclic

/-- The constructed cyclic map is injective on the actual standard metric
tube, proved from source simplicity and actual precise invariance. -/
theorem source_cyclic_standard_tube_injective (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (α : B.curves.Primitive) (hsimple : SimpleTrace B α)
    (M : SL(2, ℝ)) (hM : ∀ z : ℍ, (B.curves.representative α).deck.val z = M • z) :
    let hH := actual_primitive_matrix_hyperbolic B.surface B.curves α M hM
    let := cyclic_discreteTopology M hH
    let := cyclic_isCancelSMul M hH
    Set.InjOn (cyclicToSource B.surface hc (B.curves.representative α).deck M hM)
      (cyclicTube M hH (Real.arsinh (1/Real.sinh (B.curves.length α/2)))) := by
  dsimp only
  let hH := actual_primitive_matrix_hyperbolic B.surface B.curves α M hM
  let := cyclic_discreteTopology M hH
  let := cyclic_isCancelSMul M hH
  intro p hp q hq he
  rw [←cyclic_projection_metric_tube M hH _] at hp hq
  obtain ⟨z,hz,rfl⟩ := hp
  obtain ⟨u,hu,rfl⟩ := hq
  simp only [cyclicToSource_projection] at he
  obtain ⟨δ,hδ⟩ := (B.surface.fibers z (hc ▸ mem_univ z) u (hc ▸ mem_univ u)).mp he
  have hrange := source_axis_range_eq_hyperbolic B.surface B.curves α M hM
  have hz' : infDist z (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2)) := by rw [hrange]; exact hz
  have hu' : infDist (δ.val z) (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2)) := by rw [hδ,hrange]; exact hu
  obtain ⟨n,hn⟩ := source_simple_tube_identification_is_power B α hsimple δ z hz' hu'
  have hpow : M^n • z = u := by
    rw [matrix_zpow_representation B.surface (B.curves.representative α).deck M hM n z,←hn]
    exact hδ
  apply (OrbitSurface.projection_eq_iff (Subgroup.zpowers M) z u).mpr
  exact ⟨⟨M^n,Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩,hpow⟩

/-- A real same-source open embedded standard cyclic collar. Every map,
metric, primitive axis and period is the already fixed actual one. -/
theorem source_cyclic_standard_collar_isOpenEmbedding (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (α : B.curves.Primitive) (hsimple : SimpleTrace B α)
    (M : SL(2, ℝ)) (hM : ∀ z : ℍ, (B.curves.representative α).deck.val z = M • z) :
    let hH := actual_primitive_matrix_hyperbolic B.surface B.curves α M hM
    let := cyclic_discreteTopology M hH
    let := cyclic_isCancelSMul M hH
    Topology.IsOpenEmbedding (fun p : cyclicTube M hH
      (Real.arsinh (1/Real.sinh (B.curves.length α/2))) =>
        cyclicToSource B.surface hc (B.curves.representative α).deck M hM p.val) := by
  dsimp only
  let hH := actual_primitive_matrix_hyperbolic B.surface B.curves α M hM
  let := cyclic_discreteTopology M hH
  let := cyclic_isCancelSMul M hH
  have hi := source_cyclic_standard_tube_injective B hc α hsimple M hM
  have ho : IsOpen (cyclicTube M hH (Real.arsinh (1/Real.sinh (B.curves.length α/2)))) :=
    isOpen_lt (continuous_infDist_pt _) continuous_const
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (cyclicToSource_continuous B.surface hc (B.curves.representative α).deck M hM).comp
      continuous_subtype_val
  · intro p q hpq
    exact Subtype.ext (hi p.property q.property hpq)
  · exact (cyclicToSource_isOpenMap B.surface hc (B.curves.representative α).deck M hM).comp
      ho.isOpenMap_subtype_val

/-- Its image is the literal original source core collar, not a new model. -/
theorem source_cyclic_standard_collar_image (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (α : B.curves.Primitive)
    (M : SL(2, ℝ)) (hM : ∀ z : ℍ, (B.curves.representative α).deck.val z = M • z) :
    let hH := actual_primitive_matrix_hyperbolic B.surface B.curves α M hM
    let := cyclic_discreteTopology M hH
    let := cyclic_isCancelSMul M hH
    cyclicToSource B.surface hc (B.curves.representative α).deck M hM ''
      cyclicTube M hH (Real.arsinh (1/Real.sinh (B.curves.length α/2))) = coreCollar B.curves α :=
  cyclic_primitive_metric_tube_image B.surface hc B.curves α M hM _

end WP.V5.Stage1.NativeSeparation
