import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledStrongConvexity
import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledTriangulationFaces
import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledTriangleSkeleton
import Papers.WP.Proof.Geometry.ActualCuspCutoff.GoodVertexCutoff
import Papers.WP.Proof.Geometry.ActualCuspCutoff.CuspGraphBall

/-! Assemble the actual good-vertex cutoff on the original surface
from the genuine selected finite triangulation of its filled metric. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open Set Metric MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal.MetricConstruction

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspRelative
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The original geometric and analytic cutoff bounds on the metric of the constructed dictionary. -/
abbrev OriginalGoodLipschitzCutoffConclusion (h : SmoothCompactMetricTarget) (R D : ℝ) (A L : NNReal) : Prop :=
    ∃ dv dc : ℕ, ∀ c : ℝ, 0 < c →
      ∃ u₀ E Q : ℝ, 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧
      ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ (root : FilledPoint C.lift.group),
        let X := actualPointed C h root
        letI : MetricSpace X := X.metric
        ∀ (I V : Type) [Fintype I] [Fintype V] (verts : I → Fin 3 → V)
          (H : triangleRealization verts ≃ₜ X),
        (∀ i, Function.Injective (verts i)) →
        Function.Injective (fun i => Finset.univ.image (verts i)) →
        (∀ v, ∃ i j, verts i j = v) →
        (∀ e : Sym2 V, ((Finset.univ : Finset I).filter
          (fun i => e ∈ range (triangleEdges (verts i)))).card ≤ 2) →
        (∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ) →
        let f := realizedTriangleFace verts H
        (∀ i (p q : referenceTriangle),
          ‖Complex.equivRealProdCLM.symm (p.val-q.val)‖ ≤ (A:ℝ)*dist (f i p) (f i q)) →
        (∀ i p q, dist (f i p) (f i q) ≤ D) →
        (∀ i (S : Set referenceTriangle), MeasurableSet S →
          ENNReal.ofReal ((A:ℝ)⁻¹^2) *
            (volume : Measure (ℝ × ℝ)) (Subtype.val '' S) ≤
              areaMeasure (actualWeight C) (f i '' S) ∧
          areaMeasure (actualWeight C) (f i '' S) ≤ ENNReal.ofReal ((L:ℝ)^2) *
            (volume : Measure (ℝ × ℝ)) (Subtype.val '' S)) →
        let G := triangleOneSkeleton verts
        (Fintype.card V : ℝ≥0∞) ≤ ENNReal.ofReal (3/((A:ℝ)⁻¹^2*(Real.sqrt 3/4))) *
          areaMeasure (actualWeight C) univ ∧
        (∀ v, G.degree v ≤ 2*dv) ∧
        ∃ atFace : Fin C.atlas.count → I,
          (∀ j, newPoint C.lift.group (sourceCuspEquiv C j) ∈ range (f (atFace j))) ∧
          (∀ v, ((Finset.univ : Finset (Fin C.atlas.count)).filter
            (fun j => verts (atFace j) 0 = v)).card ≤ dc) ∧
          ∀ (j : Fin C.atlas.count) (u : ℝ), u₀ ≤ u → ∀ B : Finset V,
            (B.card : ℝ) ≤ c⁻¹*u →
            ENNReal.ofReal (c*Real.log u) ≤ effectiveResistance G (verts (atFace j) 0) B →
            ∃ φ : OrbitSurface C.lift.group → ℝ, Continuous φ ∧
              (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧
              (∀ q, infDist q (closure (cuspRegion C.lift.group normInnerCut
                (C.atlas.generator j))) ≤ R → φ q = 1) ∧
              MemLp (fun q => (φ q:ℂ)) 2 (OrbitSurface.area C.lift.group) ∧
              weakEnergy C.lift.group (fun q => (φ q:ℂ)) ≤ ENNReal.ofReal (E/Real.log u) ∧
              OrbitSurface.area C.lift.group {q | φ q ≠ 0} ≤ ENNReal.ofReal (Q*u) ∧
              (∀ p ∈ upperPlane, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ B : NNReal,
                LipschitzOnWith B (originalRealLift C.lift.group φ) U)

/-- One actual triangular homeomorphism gives the same graph, degree
and cusp multiplicities, the old neighborhood plateau, and the weak
energy and support estimates in N.3. The threshold is independent of the
surface, number of cusps, and vertex type. -/
theorem original_good_locally_lipschitz_cutoff_of_filled_triangulation
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (R D : ℝ) (hR : 0 ≤ R) (hD : 0 < D)
    (A L : NNReal) (hA : 0 < A) (hL : 0 < L) :
    OriginalGoodLipschitzCutoffConclusion Classical.smooth_compact_metric_dictionary R D A L := by
  let areaRef := Real.sqrt 3/4
  have hAreaRef : 0 < areaRef := by dsimp [areaRef]; positivity
  let a := ((A:ℝ)⁻¹^2)*areaRef
  let M := ((L:ℝ)^2)*areaRef
  have ha : 0 < a := by dsimp [a]; exact mul_pos (by positivity) hAreaRef
  have hM : 0 < M := by dsimp [M]; exact mul_pos (by positivity) hAreaRef
  obtain ⟨Rstar,hRstar,hGraph⟩ := filled_cusp_graph_ball R hR
  obtain ⟨m,hm⟩ := actual_filled_ball_graph_budget hBishop (Rstar+D) a (add_pos hRstar hD) ha
  obtain ⟨dv,dc,hPack⟩ := actual_filled_triangle_and_cusp_packing hBishop D a hD.le ha
  refine ⟨dv,dc,?_⟩
  intro c hc
  let z : ℝ := 4*((3*m : ℕ):ℝ)/c+1
  have hz : 0 < z := by dsimp [z]; positivity
  let E := (2*(A:ℝ)^2*M/areaRef)*(Real.sqrt 3/3)*(4/c)
  let Q := (dv:ℝ)*(M+dc*capCircumference)/c
  have hE : 0 < E := by dsimp [E]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity [capCircumference_pos]
  refine ⟨Real.exp z,E,Q,Real.one_lt_exp_iff.mpr hz,hE,hQ,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
  intro root
  let X := sourcePointed C root
  let : MetricSpace X := X.metric
  dsimp only
  intro I V fi fv verts H hInjective hDistinct hV hTwo hSeg hInv hDiam hArea
  let f := realizedTriangleFace verts H
  let face (i : I) := range (f i)
  let cell (i : I) := f i '' referenceTriangleInterior
  let vertex := realizedTriangleVertex verts H hV
  let G := triangleOneSkeleton verts
  let μ := areaMeasure (actualWeight C)
  have hRef : MeasurableSet referenceTriangleInterior := reference_triangle_interior_open.measurableSet
  have hClosed (i : I) : IsClosed (face i) := realized_triangle_face_closed verts H i
  have hFull : (⋃ i, face i) = univ := realized_triangle_faces_cover verts H
  have hCover (p : X) : ∃ i, p ∈ face i :=
    mem_iUnion.mp (hFull.symm ▸ mem_univ p)
  have hCell (i : I) : cell i ⊆ face i := image_subset_range _ _
  have hOpen (i : I) : IsOpen (cell i) :=
    realized_triangle_interior_open verts H hInjective hDistinct i
  have hMeas (i : I) : MeasurableSet (cell i) := (hOpen i).measurableSet
  have hDis : Pairwise (fun i j => Disjoint (cell i) (cell j)) :=
    realized_triangle_interiors_disjoint verts H hInjective hDistinct
  have hMass (i : I) : ENNReal.ofReal a ≤ μ (cell i) := by
    have h := (hArea i _ hRef).1
    rw [reference_triangle_interior_area,←ENNReal.ofReal_mul (by positivity)] at h
    exact h
  have hAreaUpper (i : I) : μ (face i) ≤ ENNReal.ofReal M := by
    have h := (hArea i univ MeasurableSet.univ).2
    have hRefall : (Subtype.val '' (univ : Set referenceTriangle)) = referenceTriangle := by
      ext x
      simp
    rw [hRefall,reference_triangle_area,←ENNReal.ofReal_mul (by positivity),image_univ] at h
    exact h
  have hAE : ∀ᵐ q ∂μ, ∃ i, q ∈ cell i :=
    realized_triangle_interiors_ae μ verts H (ENNReal.ofReal ((L:ℝ)^2))
      (fun i => (hArea i _ reference_triangle_interior_open.isClosed_compl.measurableSet).2)
  have hDiamFace (i : I) (p q : X) (hp : p ∈ face i) (hq : q ∈ face i) : dist p q ≤ D := by
    obtain ⟨s,rfl⟩ := hp
    obtain ⟨t,rfl⟩ := hq
    exact hDiam i s t
  have hSegment' (x y : X) :
      ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
          dist (γ s) (γ t) ≤ dist x y*|s-t| := by
    obtain ⟨γ,hcont,h0,h1,hcurve⟩ := hSeg x y
    exact ⟨γ,hcont,h0,h1,fun s hs t ht => (hcurve s hs t ht).le⟩
  obtain ⟨hDeg,hDegrees,hSize,hCusp,atFace,hAt,hMult⟩ :=
    hPack Γ n C root G verts vertex face cell (realized_triangle_vertices_on_face verts H hV)
      hCover hCell hMeas hDis hMass hDiamFace (fun _ _ h => h.2) hV
  refine ⟨hSize,hDegrees,atFace,hAt,hMult,?_⟩
  intro j u hu B hB hRes
  let ρ := verts (atFace j) 0
  let S := {q : OrbitSurface C.lift.group | infDist q (closure
    (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) ≤ R}
  have hAdj := triangle_one_skeleton_adj verts hInjective
  have hMeet (i k : I) (h : (face i ∩ face k).Nonempty) : ∃ a b, verts i a = verts k b :=
    realized_triangles_intersect_at_common_vertex verts H h
  have hPla (q : OrbitSurface C.lift.group) (hq : q ∈ S) :
      ∃ (i : I) (p : referenceTriangle), f i p = oldPoint C.lift.group q ∧
        ∀ l : Fin 3, G.edist ρ (verts i l) ≤ (3*m:ℕ) := by
    obtain ⟨i,p,hp⟩ := hCover (oldPoint C.lift.group q)
    let o := newPoint C.lift.group (sourceCuspEquiv C j)
    refine ⟨i,p,hp,?_⟩
    exact hGraph C j G face cell verts hClosed hAdj hMeet hCell hMeas hDis
      (fun x => hFull.symm ▸ mem_univ x) hSegment' a D ha hMass (fun i p hp q hq => hDiamFace i p q hp hq)
      m (hm Γ n C o o) (atFace j) (hAt j) 0 q hq i ⟨p,hp⟩
  have hLog := Real.log_le_log (Real.exp_pos z) hu
  rw [Real.log_exp] at hLog
  have hBudget : 4*((3*m:ℕ):ℝ) ≤ c*Real.log u := by
    have hh : 4*((3*m:ℕ):ℝ)/c ≤ Real.log u := by dsimp only [z] at hLog; linarith
    exact (div_le_iff₀ hc).mp hh |>.trans_eq (mul_comm _ _)
  exact resistance_good_vertex_original_locally_lipschitz_cutoff_of_log_budget C root G ρ verts (3*m) dv dc
    (triangle_edge_in_one_skeleton verts hInjective)
    (fun e _ => (triangle_edge_occurrences_le_faces verts hInjective e).trans (hTwo e))
    hDeg f hClosed hFull (fun _ _ _ _ h => realized_triangles_match_barycentric verts H h)
    A hInv hSegment' cell hOpen hCell hAE M c hM.le hc hAreaUpper hCusp S hPla
    u (hz.trans_le hLog) hBudget B hB hRes

/-- One actual triangular homeomorphism gives the same graph, degree
and cusp multiplicities, the old neighborhood plateau, and the weak
energy and support estimates in N.3. The threshold is independent of the
surface, number of cusps, and vertex type. -/
theorem original_good_cutoff_of_filled_triangulation
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (R D : ℝ) (hR : 0 ≤ R) (hD : 0 < D)
    (A L : NNReal) (hA : 0 < A) (hL : 0 < L) :
    ∃ dv dc : ℕ, ∀ c : ℝ, 0 < c →
      ∃ u₀ E Q : ℝ, 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧
      ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ (root : FilledPoint C.lift.group),
        let X := sourcePointed C root
        letI : MetricSpace X := X.metric
        ∀ (I V : Type) [Fintype I] [Fintype V] (verts : I → Fin 3 → V)
          (H : triangleRealization verts ≃ₜ X),
        (∀ i, Function.Injective (verts i)) →
        Function.Injective (fun i => Finset.univ.image (verts i)) →
        (∀ v, ∃ i j, verts i j = v) →
        (∀ e : Sym2 V, ((Finset.univ : Finset I).filter
          (fun i => e ∈ range (triangleEdges (verts i)))).card ≤ 2) →
        (∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ) →
        let f := realizedTriangleFace verts H
        (∀ i (p q : referenceTriangle),
          ‖Complex.equivRealProdCLM.symm (p.val-q.val)‖ ≤ (A:ℝ)*dist (f i p) (f i q)) →
        (∀ i p q, dist (f i p) (f i q) ≤ D) →
        (∀ i (S : Set referenceTriangle), MeasurableSet S →
          ENNReal.ofReal ((A:ℝ)⁻¹^2) *
            (volume : Measure (ℝ × ℝ)) (Subtype.val '' S) ≤
              areaMeasure (actualWeight C) (f i '' S) ∧
          areaMeasure (actualWeight C) (f i '' S) ≤ ENNReal.ofReal ((L:ℝ)^2) *
            (volume : Measure (ℝ × ℝ)) (Subtype.val '' S)) →
        let G := triangleOneSkeleton verts
        (Fintype.card V : ℝ≥0∞) ≤ ENNReal.ofReal (3/((A:ℝ)⁻¹^2*(Real.sqrt 3/4))) *
          areaMeasure (actualWeight C) univ ∧
        (∀ v, G.degree v ≤ 2*dv) ∧
        ∃ atFace : Fin C.atlas.count → I,
          (∀ j, newPoint C.lift.group (sourceCuspEquiv C j) ∈ range (f (atFace j))) ∧
          (∀ v, ((Finset.univ : Finset (Fin C.atlas.count)).filter
            (fun j => verts (atFace j) 0 = v)).card ≤ dc) ∧
          ∀ (j : Fin C.atlas.count) (u : ℝ), u₀ ≤ u → ∀ B : Finset V,
            (B.card : ℝ) ≤ c⁻¹*u →
            ENNReal.ofReal (c*Real.log u) ≤ effectiveResistance G (verts (atFace j) 0) B →
            ∃ φ : OrbitSurface C.lift.group → ℝ, Continuous φ ∧
              (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧
              (∀ q, infDist q (closure (cuspRegion C.lift.group normInnerCut
                (C.atlas.generator j))) ≤ R → φ q = 1) ∧
              MemLp (fun q => (φ q:ℂ)) 2 (OrbitSurface.area C.lift.group) ∧
              weakEnergy C.lift.group (fun q => (φ q:ℂ)) ≤ ENNReal.ofReal (E/Real.log u) ∧
              OrbitSurface.area C.lift.group {q | φ q ≠ 0} ≤ ENNReal.ofReal (Q*u) := by
  obtain ⟨dv,dc,hCutoff⟩ :=
    original_good_locally_lipschitz_cutoff_of_filled_triangulation hBishop R D hR hD A L hA hL
  refine ⟨dv,dc,?_⟩
  intro c hc
  obtain ⟨u₀,E,Q,hu₀,hE,hQ,hTriangles⟩ := hCutoff c hc
  refine ⟨u₀,E,Q,hu₀,hE,hQ,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  dsimp only
  intro root I V FI FV verts H hInjective hDistinct hV hTwo hSeg hInv hDiam hArea
  obtain ⟨hSize,hDegree,atFace,hAt,hMult,hGood⟩ := hTriangles Γ n C root I V verts H
    hInjective hDistinct hV hTwo hSeg hInv hDiam hArea
  refine ⟨hSize,hDegree,atFace,hAt,hMult,?_⟩
  intro j u hu B hB hRes
  obtain ⟨φ,hCont,hRange,hOne,hLp,hEnergy,hAreaOld,_hLocal⟩ := hGood j u hu B hB hRes
  exact ⟨φ,hCont,hRange,hOne,hLp,hEnergy,hAreaOld⟩

/-- Construct the smooth compact dictionary used by the original conclusion. -/
theorem original_good_locally_lipschitz_cutoff_of_filled_triangulation_with_metric_dictionary
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (R D : ℝ) (hR : 0 ≤ R) (hD : 0 < D)
    (A L : NNReal) (hA : 0 < A) (hL : 0 < L) :
    ∃ h : SmoothCompactMetricTarget, OriginalGoodLipschitzCutoffConclusion h R D A L :=
  ⟨Classical.smooth_compact_metric_dictionary, original_good_locally_lipschitz_cutoff_of_filled_triangulation hBishop R D hR hD A L hA hL⟩

end WP.V5.Spectral.PlanarCutoffs
