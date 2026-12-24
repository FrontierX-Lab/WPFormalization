import Papers.WP.Proof.External.NonsimpleAreaContainerDefinitions
import Papers.WP.Proof.Geometry.ActualNativeFaces.AreaReindex
import Papers.WP.Proof.Geometry.ActualNativeFaces.Models
import Papers.WP.Proof.Geometry.ActualCylinderAreaEstimate.GraphArea
import Papers.WP.Proof.Geometry.ActualCuspCoordinate.GraphCusp
import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.GraphPlane
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.Stage1.NonsimpleArea
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.Critical.ShortConfiguration WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.CyclicMetric
open WP.V5.Stage1.SheetFlags WP.V5.Stage1.SheetLength

section Area
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
local notation "N" => catalogueNetwork B hc l s
variable [hConn : PreconnectedSpace (catalogueNetwork B hc l s).support]
  (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬ SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "C" => graphFaces B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "Ω" => graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
include hConn
attribute [local instance] sourceDiscrete sourceFree componentDiscrete componentFree

/-- All three actual face types use the same counted graph-boundary
measure, so their total uses the original side budget exactly once. -/
theorem actual_catalogue_support_area_le :
    (Q).model.surface.area univ ≤ 2 * ENNReal.ofReal (∑ γ ∈ s, B.curves.length γ) := by
  obtain ⟨D,hD,hC⟩ := actual_support_collared_neighborhood B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon (catalogueNetwork_axis B hc l s)
  let : Fintype C := Fintype.ofEquiv (D.rotation.BoundaryCycle N)
    (cycleFaceEquiv B hc l s z hz N (catalogueNetwork_support B hc l s) hNon D hD hC)
  let traceLength (c : C) : ℝ≥0∞ :=
    (Measure.hausdorffMeasure 1 : Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
      (graphBoundaryPart B hc l s z hz hNon c)
  have hface (c : C) : (Q).model.surface.area (Ω c) ≤ traceLength c := by
    rcases face_full_alternatives B hc l s z hz N
        (catalogueNetwork_support B hc l s) hNon D hD hC c with h | h | h
    · exact PlaneArea.actual_plane_face_area_le_graph_boundary B hc l s z hz hNon c h
    · exact CylinderAreaEstimate.actual_boundary_face_area_le_graph_boundary B hc l s z hz hNon c h
    · exact CuspCoordinate.actual_cusp_face_area_le_graph_boundary B hc l s z hz hNon c h
  have htotal := actual_model_graph_boundary_sum_le_original_periods B hc l s z hz hNon
  simp_rw [graphBoundaryPart_ambient_measure] at htotal
  calc
    _ = ∑ c : C, (Q).model.surface.area (Ω c) :=
      native_area_eq_sum_actual_faces B hc l s z hz N
        (catalogueNetwork_support B hc l s) hNon D hD hC
    _ = ∑' c : C, (Q).model.surface.area (Ω c) := (tsum_fintype _).symm
    _ ≤ ∑' c : C, traceLength c := ENNReal.tsum_le_tsum hface
    _ ≤ _ := htotal

end Area

/-- The original auxiliary container comes from the actual singleton
geodesic graph and its genuine intrinsic completion. -/
theorem smallAreaContainer_proved : SmallAreaContainerTarget.{u,v} := by
  intro B hc γ hns
  let l := CoherentLift.chosenSourceLift B.surface
  let s : Finset B.curves.Primitive := {γ}
  let z := (B.curves.representative γ).axis 0
  have hz : B.surface.project z ∈ carrier B s := by
    exact mem_iUnion₂.mpr ⟨γ, Finset.mem_singleton_self γ, z, mem_range_self 0, rfl⟩
  have hConnSet : IsPreconnected (carrier B s) := by
    rw [show carrier B s = B.curves.trace γ by simp [carrier, s]]
    exact primitive_trace_preconnected B γ
  let : PreconnectedSpace (catalogueNetwork B hc l s).support :=
    catalogueNetwork_preconnected B hc l s hConnSet
  have hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬ SimpleTrace B δ :=
    Or.inr ⟨γ, Finset.mem_singleton_self γ, hns⟩
  let N := catalogueNetwork B hc l s
  let hN := catalogueNetwork_support B hc l s
  let Q := CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
  refine ⟨Q, CoreAmbientCut.actualCorePiece_region B hc l s z hz N hN hNon,
    CoreAmbientCut.actualCorePiece_contains B hc l s z hz N hN hNon γ (Finset.mem_singleton_self γ), ?_⟩
  have hArea : Q.model.surface.area univ ≤ 2 * ENNReal.ofReal (B.curves.length γ) := by
    simpa only [s, Finset.sum_singleton] using actual_catalogue_support_area_le B hc l s z hz hNon
  apply hArea.trans
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos : 0 ≤ B.curves.length γ := (B.curves.representative γ).period_pos.le
  exact ENNReal.ofReal_le_ofReal (by linarith)

end WP.V5.Stage1.NonsimpleArea
