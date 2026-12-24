import Papers.WP.Proof.Geometry.ActualCuspCutoff.TriangulatedGoodVertex

/-! Apply the ordinary bounded-geometry triangulation theorem to the
same smooth compact filling that appears in N.4 and in the weak cutoff. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open Set Metric MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal.MetricConstruction

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspAngularNorm
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

/-- An ordinary finite closed surface triangulation, with a real
homeomorphism to the specified metric surface. Face maps use the same
recognized global barycentric coordinates. -/
structure ClosedSurfaceTriangulation (X : ProperPointedMeasured) (A L : NNReal) (D : ℝ) where
  Face : Type
  Vertex : Type
  faceFinite : Fintype Face
  vertexFinite : Fintype Vertex
  vertices : Face → Fin 3 → Vertex
  vertexDistinct : ∀ i, Function.Injective (vertices i)
  faceDistinct : Function.Injective (fun i => Finset.univ.image (vertices i))
  vertexCover : ∀ v, ∃ i j, vertices i j = v
  edgeFaceCount : letI := faceFinite
    ∀ e : Sym2 Vertex, ((Finset.univ : Finset Face).filter
      (fun i => e ∈ range (triangleEdges (vertices i)))).card ≤ 2
  homeomorph : triangleRealization vertices ≃ₜ X
  inverseDist : ∀ i (p q : referenceTriangle),
    ‖Complex.equivRealProdCLM.symm (p.val-q.val)‖ ≤ (A:ℝ)*
      dist (realizedTriangleFace vertices homeomorph i p) (realizedTriangleFace vertices homeomorph i q)
  forwardDist : ∀ i (p q : referenceTriangle),
    dist (realizedTriangleFace vertices homeomorph i p) (realizedTriangleFace vertices homeomorph i q)
        ≤ (L:ℝ)*‖Complex.equivRealProdCLM.symm (p.val-q.val)‖
  diameterLe : ∀ i p q,
    dist (realizedTriangleFace vertices homeomorph i p) (realizedTriangleFace vertices homeomorph i q) ≤ D

/-- Bowditch, Theorem 1.1, specialized to smooth compact surfaces.
The triangular homeomorphism and the stated bounds belong to its
ordinary conclusion. No cutoff, cusp or random law appears here. -/
def BowditchClosedSurfaceTriangulation : Prop :=
  ∀ K χ : ℝ, 0 < K → 0 < χ →
    ∃ (A L : NNReal) (D : ℝ), 0 < A ∧ 0 < L ∧ 0 < D ∧
      ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      CompactSpace X → IsConnected (univ : Set X) →
      (∀ p : X, |gaussianCurvature g.weight p| ≤ K) →
      (∀ o : X, ∀ r : ℝ, 0 < r → r < χ → IsN1StronglyConvexBall o r) →
      Nonempty (ClosedSurfaceTriangulation X A L D)

/-- The uniform Bowditch triangles and minimizing segments on the original smooth metric. -/
abbrev ActualFilledBowditchTriangulationConclusion (h : SmoothCompactMetricTarget) : Prop :=
    ∃ (A L : NNReal) (D : ℝ), 0 < A ∧ 0 < L ∧ 0 < D ∧
      ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
        letI := C.discrete
        letI := C.free
        ∀ root : FilledPoint C.lift.group,
          let X := actualPointed C h root
          letI : MetricSpace X := X.metric
          Nonempty (ClosedSurfaceTriangulation X A L D) ∧
            (∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)

/-- The uniform classical theorem supplies finite actual triangles of
the very same filled metric. The convexity and the minimizing segments
are supplied by the checked N.4 geometry comparison above. -/
theorem actual_filled_bowditch_triangulation (hMin : NormalMinimizingSegmentComparison)
    (hHess : SquaredDistanceHessianComparison) (hBow : BowditchClosedSurfaceTriangulation) :
    ActualFilledBowditchTriangulationConclusion Classical.smooth_compact_metric_dictionary := by
  obtain ⟨K,χ,hK,hχ,hBounds⟩ := actual_filled_uniform_strong_convexity hMin hHess
  obtain ⟨A,L,D,hA,hL,hD,hTri⟩ := hBow K χ hK hχ
  refine ⟨A,L,D,hA,hL,hD,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro root
  dsimp only
  let X := sourcePointed C root
  let : MetricSpace X := X.metric
  let g := sourceGeometry C root
  have hCompact : CompactSpace X := normal_source_filling_compact C
  have hConnected : IsConnected (univ : Set X) := by
    change IsConnected (univ : Set (FilledPoint C.lift.group))
    exact isConnected_univ
  obtain ⟨hCurv,hConv,hSeg⟩ := hBounds Γ n C root
  exact ⟨hTri X g hCompact hConnected hCurv hConv,hSeg⟩


/-- The ordinary area estimate for a bilipschitz map from a subset of the
Euclidean plane into a smooth Riemannian surface. The two sides use the
same convention for Riemannian and Euclidean area. -/
def BiLipschitzFaceAreaComparison : Prop :=
  ∀ (X : ProperPointedMeasured) (_g : SmoothRealization X) (f : referenceTriangle → X)
    (A L : NNReal), 0 < A → 0 < L →
    (∀ p q : referenceTriangle,
      ‖Complex.equivRealProdCLM.symm (p.val-q.val)‖ ≤ (A:ℝ)*dist (f p) (f q)) →
    (∀ p q : referenceTriangle,
      dist (f p) (f q) ≤ (L:ℝ)*‖Complex.equivRealProdCLM.symm (p.val-q.val)‖) →
    ∀ S : Set referenceTriangle, MeasurableSet S →
      ENNReal.ofReal ((A:ℝ)⁻¹^2) * (volume : Measure (ℝ × ℝ)) (Subtype.val '' S) ≤
        X.measure (f '' S) ∧
      X.measure (f '' S) ≤
        ENNReal.ofReal ((L:ℝ)^2) * (volume : Measure (ℝ × ℝ)) (Subtype.val '' S)

/-- The same cusp assignment and all pre-smoothing estimates on the original filled metric. -/
abbrev ActualFilledPresmoothingConclusion (h : SmoothCompactMetricTarget) (R : ℝ) : Prop :=
    ∃ (A L : NNReal) (D P : ℝ) (dv dc : ℕ),
      0 < A ∧ 0 < L ∧ 0 < D ∧ 0 < P ∧ ∀ c : ℝ, 0 < c →
      ∃ u₀ E Q : ℝ, 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧
      ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ root : FilledPoint C.lift.group,
        let X := actualPointed C h root
        letI : MetricSpace X := X.metric
        ∃ T : ClosedSurfaceTriangulation X A L D,
        letI := T.vertexFinite
        let G := triangleOneSkeleton T.vertices
        (Fintype.card T.Vertex : ℝ≥0∞) ≤ ENNReal.ofReal P * areaMeasure (actualWeight C) univ ∧
        (∀ v, G.degree v ≤ 2*dv) ∧
        ∃ assign : Fin n → T.Vertex,
          (∀ v, ((Finset.univ : Finset (Fin n)).filter (fun j => assign j = v)).card ≤ dc) ∧
          ∀ (j : Fin n) (u : ℝ), u₀ ≤ u → ∀ B : Finset T.Vertex,
            (B.card : ℝ) ≤ c⁻¹*u →
            ENNReal.ofReal (c*Real.log u) ≤ effectiveResistance G (assign j) B →
            ∃ φ : OrbitSurface C.lift.group → ℝ, Continuous φ ∧
              (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧
              (∀ q, infDist q (closure (cuspRegion C.lift.group normInnerCut
                (C.atlas.generator (C.labels j)))) ≤ R → φ q = 1) ∧
              MemLp (fun q => (φ q:ℂ)) 2 (OrbitSurface.area C.lift.group) ∧
              weakEnergy C.lift.group (fun q => (φ q:ℂ)) ≤ ENNReal.ofReal (E/Real.log u) ∧
              OrbitSurface.area C.lift.group {q | φ q ≠ 0} ≤ ENNReal.ofReal (Q*u)

/-- For every original source choose one actual finite triangulation
and assign its original named cusps to the vertices on that triangulation.
The graph bounds and all pre-smoothing estimates share that choice. -/
theorem actual_filled_presmoothing_from_bowditch
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (R : ℝ) (hR : 0 ≤ R) :
    ActualFilledPresmoothingConclusion Classical.smooth_compact_metric_dictionary R := by
  obtain ⟨A,L,D,hA,hL,hD,hTri⟩ := actual_filled_bowditch_triangulation hMin hHess hBow
  obtain ⟨dv,dc,hGoodall⟩ :=
    original_good_cutoff_of_filled_triangulation hBishop R D hR hD A L hA hL
  let P : ℝ := 3/((A:ℝ)⁻¹^2*(Real.sqrt 3/4))
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨A,L,D,P,dv,dc,hA,hL,hD,hP,?_⟩
  intro c hc
  obtain ⟨u₀,E,Q,hu₀,hE,hQ,hGood⟩ := hGoodall c hc
  refine ⟨u₀,E,Q,hu₀,hE,hQ,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  intro root
  dsimp only
  let X := sourcePointed C root
  let : MetricSpace X := X.metric
  let g := sourceGeometry C root
  obtain ⟨⟨T⟩,hSeg⟩ := hTri Γ n C root
  let _ := T.faceFinite
  let _ := T.vertexFinite
  let f := realizedTriangleFace T.vertices T.homeomorph
  have hh (i : T.Face) (S : Set referenceTriangle) (hS : MeasurableSet S) :
      ENNReal.ofReal ((A:ℝ)⁻¹^2) * (volume : Measure (ℝ × ℝ)) (Subtype.val '' S) ≤
          areaMeasure (actualWeight C) (f i '' S) ∧
      areaMeasure (actualWeight C) (f i '' S) ≤ ENNReal.ofReal ((L:ℝ)^2) *
        (volume : Measure (ℝ × ℝ)) (Subtype.val '' S) :=
    hArea X g (f i) A L hA hL (T.inverseDist i) (T.forwardDist i) S hS
  obtain ⟨hSize,hDeg,atFace,_hAt,hMult,hCut⟩ := hGood Γ n C root T.Face T.Vertex T.vertices
    T.homeomorph T.vertexDistinct T.faceDistinct T.vertexCover T.edgeFaceCount hSeg
    T.inverseDist T.diameterLe hh
  let assign (j : Fin n) := T.vertices (atFace (C.labels j)) 0
  refine ⟨T,hSize,hDeg,assign,?_,fun j => hCut (C.labels j)⟩
  intro v
  apply le_trans _ (hMult v)
  apply Finset.card_le_card_of_injOn C.labels
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
  · exact C.labels.injective.injOn

/-- Construct the smooth compact dictionary used by the original conclusion. -/
theorem actual_filled_bowditch_triangulation_with_metric_dictionary (hMin : NormalMinimizingSegmentComparison)
    (hHess : SquaredDistanceHessianComparison) (hBow : BowditchClosedSurfaceTriangulation) :
    ∃ h : SmoothCompactMetricTarget, ActualFilledBowditchTriangulationConclusion h :=
  ⟨Classical.smooth_compact_metric_dictionary, actual_filled_bowditch_triangulation hMin hHess hBow⟩

/-- Construct the smooth compact dictionary used by the original conclusion. -/
theorem actual_filled_presmoothing_from_bowditch_with_metric_dictionary
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ h : SmoothCompactMetricTarget, ActualFilledPresmoothingConclusion h R :=
  ⟨Classical.smooth_compact_metric_dictionary, actual_filled_presmoothing_from_bowditch hMin hHess hBow hArea hBishop R hR⟩

end WP.V5.Spectral.PlanarCutoffs
