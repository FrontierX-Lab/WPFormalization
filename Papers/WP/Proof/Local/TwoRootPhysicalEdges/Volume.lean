import Papers.WP.Proof.Local.TwoRootPhysicalEdges.Descriptor
import Papers.WP.Proof.Local.CutEdgeReindex.LengthMeasure
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport

/-! The SAME geometric WP component volumes under one actual physical
edge ordering, via the existing true boundary polynomial reindexing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
universe u v
namespace WP.V5.Stage1.PairEdges
open WP.External WP.V5.CutEdgeReindex
variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  {n r s : ℕ} (D : MulticurveCutData n s) (e : Fin r≃Fin s)

/-- Every actual geometric child volume, with its complete original
boundary vector, is unchanged by the true common physical reindexing. -/
theorem edgePullback_component_volume (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (y : Fin s→ℝ) (hy : ∀i,0≤y i) (c : Fin D.components) :
    wpVolume G ((edgePullback D e).genus c) ((edgePullback D e).boundaryCount c)
      ((edgePullback D e).boundaryLengths (y∘e) c)=
      wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths y c):=by
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _
    (edgePullback_stable D e st c)
    ((edgePullback D e).boundaryLengths_nonneg (y∘e) (fun i=>hy (e i)) c),
    WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (st c)
      (D.boundaryLengths_nonneg y hy c),←complete_boundary_length_vector D e y c]
  exact WP.boundaryVolumeModel_reindex P (D.genus c) _ _ (D.boundaryLengths y c)
    (completeBoundaryIndexEquiv D e c)

/-- No child is omitted or duplicated in the full actual volume product. -/
theorem edgePullback_volume_product (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (y : Fin s→ℝ) (hy : ∀i,0≤y i) :
    (edgePullback D e).volumeProduct G (y∘e)=D.volumeProduct G y:=by
  unfold MulticurveCutData.volumeProduct
  apply Finset.prod_congr rfl
  intro c _hc
  exact edgePullback_component_volume G D e st y hy c

end WP.V5.Stage1.PairEdges
