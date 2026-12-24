import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshScale
/-! Uniform weighted triangulations of the compact metric fillings. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal.MetricConstruction

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspAngularNorm
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.UniformInjectivity

set_option maxHeartbeats 2500000 in
-- Specialize the normal-coordinate construction through the original smooth metric dictionary.
theorem actual_filled_uniform_triangulation :
    ActualFilledBowditchTriangulationConclusion Classical.smooth_compact_metric_dictionary := by
  obtain ⟨K, hK, hCurv⟩ := actual_filled_gaussian_curvature_uniform
  obtain ⟨ε, hε, hInj⟩ := actual_uniform_global_injectivity
  obtain ⟨A, L, D, hA, hL, hD, htri⟩ := Mesh.uniform_triangulation hK hε
  refine ⟨A, L, D, hA, hL, hD, ?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro root
  dsimp only
  let X := sourcePointed C root
  let : MetricSpace X := X.metric
  let g := sourceGeometry C root
  have hCompact : CompactSpace X := normal_source_filling_compact C
  have hConn : IsConnected (univ : Set X) := by
    change IsConnected (univ : Set (FilledPoint C.lift.group))
    exact isConnected_univ
  have hC (p : X) := hCurv Γ n C p
  have hI : ENNReal.ofReal ε ≤ globalInjectivityRadius (actualWeight C) := (hInj Γ n C).le
  have hM := actual_normal_minimizing_segment_comparison X g hConn ε hε hI
  exact ⟨htri X g hC hI, fun x y => (hM x y).imp (fun _ h => h.1)⟩

theorem actual_filled_uniform_triangulation_dictionary :
    ∃ h : SmoothCompactMetricTarget, ActualFilledBowditchTriangulationConclusion h :=
  ⟨Classical.smooth_compact_metric_dictionary, actual_filled_uniform_triangulation⟩

end WP.V5.Spectral.PlanarCutoffs
