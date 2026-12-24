import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshPacking
/-! Geometric pre-smoothing for Appendix N.3 using the actual triangular
metric, the original graph and the physical cusp labels. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspRelative
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Stage1.FermiCollar.ClassicalTargets

open private incidence_bound from Papers.WP.Proof.Local.JointCuspPacking

set_option maxHeartbeats 3600000 in
-- Graph energy, old support area and the original metric must all use the same mesh.
open _root_.Classical in
theorem actual_uniform_presmoothing (R : ℝ) (hR : 0 ≤ R) :
    ActualFilledPresmoothingConclusion Classical.smooth_compact_metric_dictionary R := by
  obtain ⟨A, L, D, P, d, K, hA, hL, hD, hP, hmesh⟩ := actual_uniform_geometric_mesh
  let a := (A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)
  let M := (L : ℝ) ^ 2 * (Real.sqrt 3 / 4)
  let dv := 2 ^ (d + 1)
  have ha : 0 < a := by unfold a; positivity
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨R₀, hR₀, hgraph⟩ := filled_cusp_graph_ball R hR
  obtain ⟨b, _, hball⟩ := triangulated_ball_bound A L hA hL (R₀ + D) (by positivity)
  let m := ⌈b / a⌉₊
  have hcap : ENNReal.ofReal b ≤ (m : ℝ≥0∞) * ENNReal.ofReal a := by
    have h : b ≤ (m : ℝ) * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
    exact (ENNReal.ofReal_le_ofReal h).trans_eq
      (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast])
  refine ⟨A, L, D, P, d, K, hA, hL, hD, hP, ?_⟩
  intro c hc
  let z := 4 * ((3 * m : ℕ) : ℝ) / c + 1
  let E := (2 * (A : ℝ) ^ 2 * M / (Real.sqrt 3 / 4)) * (Real.sqrt 3 / 3) * (4 / c)
  let Q := (dv : ℝ) * (M + K * capCircumference) / c
  have hz : 0 < z := by unfold z; positivity
  have hE : 0 < E := by unfold E; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity [capCircumference_pos]
  refine ⟨Real.exp z, E, Q, Real.one_lt_exp_iff.mpr hz, hE, hQ, ?_⟩
  intro Γ n C
  let _ := C.discrete
  let _ := C.free
  let _ : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let _ : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
  intro root
  let X := sourcePointed C root
  let _ : MetricSpace X := X.metric
  let _ : MeasurableSpace X := borel _
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨T, hseg, hdeg, hsize, hcusp, atFace, hat, hmult⟩ := hmesh Γ n C root
  let _ := T.vertexFinite
  let _ := T.faceFinite
  let f := realizedTriangleFace T.vertices T.homeomorph
  let G := triangleOneSkeleton T.vertices
  let assign (i : Fin n) := T.vertices (atFace i) 0
  let face (i : T.Face) := range (f i)
  let cell (i : T.Face) := f i '' referenceTriangleInterior
  let μ := areaMeasure (actualWeight C)
  let g := sourceGeometry C root
  have hclosed (i : T.Face) : IsClosed (face i) :=
    realized_triangle_face_closed T.vertices T.homeomorph i
  have hcover : (⋃ i, face i) = univ := realized_triangle_faces_cover T.vertices T.homeomorph
  have hopen (i : T.Face) : IsOpen (cell i) :=
    realized_triangle_interior_open T.vertices T.homeomorph T.vertexDistinct T.faceDistinct i
  have hdis : Pairwise (fun i j => Disjoint (cell i) (cell j)) :=
    realized_triangle_interiors_disjoint T.vertices T.homeomorph T.vertexDistinct T.faceDistinct
  have hsub (i) : cell i ⊆ face i := image_subset_range _ _
  have hmass (i) : ENNReal.ofReal a ≤ μ (cell i) := T.faceMass_lower g hA hL i
  have hh (i : T.Face) (S : Set referenceTriangle) (hS : MeasurableSet S) :=
    (actual_bilipschitz_face_area X g (f i) A L hA hL (T.inverseDist i)
      (T.forwardDist i) S hS).2
  have hupper (i : T.Face) : μ (face i) ≤ ENNReal.ofReal M := by
    have h := hh i univ MeasurableSet.univ
    have hv : Subtype.val '' (univ : Set referenceTriangle) = referenceTriangle := by
      ext
      simp
    rw [hv, reference_triangle_area, ← ENNReal.ofReal_mul (by positivity), image_univ] at h
    exact h
  have hae : ∀ᵐ q ∂μ, ∃ i, q ∈ cell i := realized_triangle_interiors_ae μ
    T.vertices T.homeomorph (ENNReal.ofReal ((L : ℝ) ^ 2))
    (fun i => hh i _ reference_triangle_interior_open.isClosed_compl.measurableSet)
  have hd (i : T.Face) (x : X) (hx : x ∈ face i) (y : X) (hy : y ∈ face i) :
      dist x y ≤ D := by
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact T.diameterLe i p q
  have hs (x y : X) : ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ dist x y * |s - t| := by
    obtain ⟨γ, hγ, h0, h1, hdist⟩ := hseg x y
    exact ⟨γ, hγ, h0, h1, fun s hs t ht => (hdist s hs t ht).le⟩
  refine ⟨T, hsize, fun v => (hdeg v).trans (by omega), assign, hmult, ?_⟩
  intro j u hu B hB hRes
  let S := {q : OrbitSurface C.lift.group | infDist q (closure
    (cuspRegion C.lift.group normInnerCut (C.atlas.generator (C.labels j)))) ≤ R}
  have hplateau (q : OrbitSurface C.lift.group) (hq : q ∈ S) :
      ∃ (i : T.Face) (p : referenceTriangle), f i p = oldPoint C.lift.group q ∧
        ∀ l : Fin 3, G.edist (assign j) (T.vertices i l) ≤ (3 * m : ℕ) := by
    have hq' : oldPoint C.lift.group q ∈ ⋃ i, face i := hcover.symm ▸ mem_univ _
    obtain ⟨i, p, hp⟩ := mem_iUnion.mp hq'
    let o := newPoint C.lift.group (sourceCuspEquiv C (C.labels j))
    refine ⟨i, p, hp, ?_⟩
    exact hgraph C (C.labels j) G face cell T.vertices hclosed
      (triangle_one_skeleton_adj _ T.vertexDistinct)
      (fun _ _ h => realized_triangles_intersect_at_common_vertex T.vertices T.homeomorph h)
      hsub (fun i => (hopen i).measurableSet) hdis (fun x => hcover.symm ▸ mem_univ x)
      hs a D ha hmass hd m ((hball X g D T hseg o).trans hcap)
      (atFace j) (hat j) 0 q hq i ⟨p, hp⟩
  have hlog := Real.log_le_log (Real.exp_pos z) hu
  rw [Real.log_exp] at hlog
  have hbudget : 4 * ((3 * m : ℕ) : ℝ) ≤ c * Real.log u := by
    have h : 4 * ((3 * m : ℕ) : ℝ) / c ≤ Real.log u := by unfold z at hlog; linarith
    exact ((div_le_iff₀ hc).mp h).trans_eq (mul_comm _ _)
  exact resistance_good_vertex_original_cutoff_of_log_budget C root G (assign j)
    T.vertices (3 * m) dv K (triangle_edge_in_one_skeleton _ T.vertexDistinct)
    (fun e _ => (triangle_edge_occurrences_le_faces _ T.vertexDistinct e).trans
      (T.edgeFaceCount e)) (incidence_bound T hdeg) f hclosed hcover
    (fun _ _ _ _ h => realized_triangles_match_barycentric T.vertices T.homeomorph h)
    A T.inverseDist hs cell hopen hsub hae M c hM.le hc hupper hcusp S hplateau
    u (hz.trans_le hlog) hbudget B hB hRes

theorem actual_uniform_presmoothing_dictionary (R : ℝ) (hR : 0 ≤ R) :
    ∃ h : SmoothCompactMetricTarget, ActualFilledPresmoothingConclusion h R :=
  ⟨Classical.smooth_compact_metric_dictionary, actual_uniform_presmoothing R hR⟩

end WP.V5.Spectral.PlanarCutoffs
