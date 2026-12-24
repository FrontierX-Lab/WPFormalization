import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshActual
/-! Incidence, area and degree bounds on the constructed weighted mesh. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative
open scoped UpperHalfPlane MatrixGroups

set_option maxHeartbeats 2500000 in
-- The filled surface is represented through the original metric dictionary.
open _root_.Classical in
theorem actual_uniform_geometric_mesh :
    ∃ (A L : NNReal) (D P : ℝ) (d K : ℕ), 0 < A ∧ 0 < L ∧ 0 < D ∧ 0 < P ∧
    ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n)
      (root : FilledPoint C.lift.group), let Y := sourcePointed C root
      let _ : MetricSpace Y := Y.metric
      ∃ T : ClosedSurfaceTriangulation Y A L D,
        letI := T.vertexFinite
        (∀ x y : Y, ∃ γ : ℝ → Y, IsN1MinimizingSegment x y γ) ∧
        (∀ v, (triangleOneSkeleton T.vertices).degree v ≤ d) ∧
        (Fintype.card T.Vertex : ℝ≥0∞) ≤ ENNReal.ofReal P * Y.measure univ ∧
        (∀ i, (oldSupportCusps C (range
          (realizedTriangleFace T.vertices T.homeomorph i))).card ≤ K) ∧
        ∃ atFace : Fin n → T.Face,
          (∀ i, newPoint C.lift.group (sourceCuspEquiv C (C.labels i)) ∈
            range (realizedTriangleFace T.vertices T.homeomorph (atFace i))) ∧
          ∀ v, (Finset.univ.filter (fun i => T.vertices (atFace i) 0 = v)).card ≤ K := by
  obtain ⟨A, L, D, hA, hL, hD, hmesh⟩ :=
    actual_filled_uniform_triangulation
  obtain ⟨d, hdeg⟩ := actual_degree_bound A L hA hL
  obtain ⟨r, hr, hpack⟩ := actual_n1_closed_cusp_packing
  obtain ⟨b, hb, hball⟩ := triangulated_ball_bound A L hA hL (D + 2 * r + 1) (by positivity)
  let a := (A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨A, L, D, 3 / a, d, ⌈b / capLowerMass⌉₊, hA, hL, hD, by positivity, ?_⟩
  intro Γ n C root Y _inst
  let _ := C.discrete
  let _ := C.free
  obtain ⟨⟨T⟩, hseg⟩ := hmesh _ _ C root
  let _ := T.vertexFinite
  let _ := T.faceFinite
  let g := sourceGeometry C root
  have hsize := T.vertex_area_charge ha (T.faceMass_lower g hA hL)
  let vertex := realizedTriangleVertex T.vertices T.homeomorph T.vertexCover
  let face := fun i => range (realizedTriangleFace T.vertices T.homeomorph i)
  have hvert := realized_triangle_vertices_on_face T.vertices T.homeomorph T.vertexCover
  obtain ⟨atFace, hat⟩ := triangle_center_selection T
    (fun j => newPoint C.lift.group (sourceCuspEquiv C j))
  let assign (j : Fin C.atlas.count) := T.vertices (atFace j) 0
  have hd (i : T.Face) (x y : Y) (hx : x ∈ face i) (hy : y ∈ face i) : dist x y ≤ D := by
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact T.diameterLe i p q
  obtain ⟨hm, hs⟩ := hpack _ _ C root assign vertex (fun i => vertex (T.vertices i 0))
    face D b hb (hball _ g D T hseg)
    (fun j => hd _ _ _ (hat j) (hvert _ 0))
    (fun i x hx => hd i _ _ hx (hvert _ 0))
  refine ⟨T, hseg, hdeg _ g D T, hsize, hs, fun i => atFace (C.labels i),
    fun i => hat (C.labels i), ?_⟩
  intro v
  apply le_trans _ (hm v)
  apply Finset.card_le_card_of_injOn C.labels
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · exact C.labels.injective.injOn

end WP.V5.Spectral.PlanarCutoffs
