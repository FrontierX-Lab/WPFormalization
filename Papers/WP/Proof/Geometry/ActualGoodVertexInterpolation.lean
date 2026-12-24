import Papers.WP.Proof.Geometry.ActualCuspCutoff.TriangulatedGoodVertex
import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.UniformLocalAnalysis

/-! Fixed-radius area control on the filled metric and the original good-vertex interpolation. -/

noncomputable section
set_option autoImplicit false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspRelative
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.FilledWeightArea

/-- A one-step enlargement contains points close to a whole small ball in the old ball. -/
private theorem inner_ball_on_segment {X : Type} [MetricSpace X]
    (seg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)
    {a R : ℝ} (ha : 0 < a) (hR : a ≤ R) {o x : X} (hx : x ∈ ball o (R + a)) :
    ∃ z, ball z a ⊆ ball x (3 * a) ∩ ball o R := by
  suffices ∃ z, dist z o ≤ R - a ∧ dist z x < 2 * a by
    obtain ⟨z, hzo, hzx⟩ := this
    refine ⟨z, fun w hw ↦ ?_⟩
    rw [mem_ball] at hw
    exact ⟨mem_ball.mpr (by linarith [dist_triangle w z x]),
      mem_ball.mpr (by linarith [dist_triangle w z o])⟩
  rw [mem_ball, dist_comm] at hx
  by_cases hd : dist o x ≤ R - a
  · exact ⟨x, dist_comm x o ▸ hd, by rw [dist_self]; positivity⟩
  have hp : 0 < dist o x := by linarith
  obtain ⟨γ, _, h0, h1, hdist⟩ := seg o x
  let t := (R - a) / dist o x
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hp.le,
    (div_le_iff₀ hp).mpr (by linarith)⟩
  have heq : dist o x * t = R - a := mul_div_cancel₀ _ hp.ne'
  have hl := hdist t ht 0 ⟨le_rfl, zero_le_one⟩
  have hr := hdist t ht 1 ⟨zero_le_one, le_rfl⟩
  rw [h0, sub_zero, abs_of_nonneg ht.1, heq] at hl
  rw [h1, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hr
  exact ⟨γ t, hl.le, by linarith⟩

/-- Double-count close pairs. The constants only use actual balls at scales a and 3a. -/
private theorem ball_step_by_pairs (X : ProperPointedMeasured)
    (seg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)
    {a R : ℝ} (ha : 0 < a) (hR : a ≤ R) {c M : ℝ≥0∞}
    (lo : ∀ z : X, c ≤ X.measure (ball z a))
    (hi : ∀ z : X, X.measure (ball z (3 * a)) ≤ M) (o : X) :
    c * X.measure (ball o (R + a)) ≤ M * X.measure (ball o R) := by
  let μ := X.measure
  let s := ball o (R + a)
  let t := ball o R
  let F : X → X → ℝ≥0∞ := fun x ↦ (ball x (3 * a)).indicator 1
  have hF : Measurable (Function.uncurry F) := by
    let D := {p : X × X | dist p.2 p.1 < 3 * a}
    have hD : MeasurableSet D := (isOpen_lt (continuous_snd.dist continuous_fst)
      continuous_const).measurableSet
    have e : Function.uncurry F = D.indicator (1 : X × X → ℝ≥0∞) := by
      ext ⟨x, y⟩
      simp [Function.uncurry, F, D, Set.indicator, mem_ball]
    rw [e]
    exact measurable_one.indicator hD
  calc
    _ = ∫⁻ _x in s, c ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in s, ∫⁻ y in t, F x y ∂μ ∂μ := by
      apply setLIntegral_mono' measurableSet_ball
      intro x hx
      obtain ⟨z, hz⟩ := inner_ball_on_segment seg ha hR hx
      change c ≤ ∫⁻ y, (ball x (3 * a)).indicator 1 y ∂μ.restrict t
      rw [lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball]
      exact (lo z).trans (measure_mono hz)
    _ = ∫⁻ y in t, ∫⁻ x in s, F x y ∂μ ∂μ := lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ _y in t, M ∂μ := by
      apply setLIntegral_mono' measurableSet_ball
      intro y _
      have e : (fun x ↦ F x y) = (ball y (3 * a)).indicator 1 := by
        funext x
        simp [F, Set.indicator, mem_ball, dist_comm x y]
      rw [e, lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball]
      exact (measure_mono inter_subset_left).trans (hi y)
    _ = _ := setLIntegral_const _ _

/-- A uniform fixed-radius bound from two small scales, before choosing the space. -/
private theorem volume_budget {a c M : ℝ} (ha : 0 < a) (hc : 0 < c) (hM : 0 < M)
    (R : ℝ) : ∃ b : ℝ, 0 < b ∧ ∀ X : ProperPointedMeasured,
    (∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ) →
    (∀ z : X, ENNReal.ofReal c ≤ X.measure (ball z a)) →
    (∀ z : X, X.measure (ball z (3 * a)) ≤ ENNReal.ofReal M) →
    ∀ o : X, X.measure (ball o R) ≤ ENNReal.ofReal b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (R / a)
  refine ⟨M * (M / c) ^ n, by positivity, ?_⟩
  intro X seg lo hi o
  have aux (k : ℕ) : X.measure (ball o (a + (k : ℝ) * a)) ≤
      ENNReal.ofReal (M * (M / c) ^ k) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
      exact (measure_mono (ball_subset_ball (by linarith : a ≤ 3 * a))).trans (hi o)
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hc).ne'
        ENNReal.ofReal_ne_top).mp
      rw [mul_comm _ (ENNReal.ofReal c)]
      refine (ball_step_by_pairs X seg ha (le_add_of_nonneg_right (by positivity)) lo hi o).trans ?_
      refine (mul_le_mul_right ih _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul (by positivity), pow_succ]
      congr 1
      field_simp
  have hR := (div_lt_iff₀ ha).mp hn
  exact (measure_mono (ball_subset_ball (by linarith : R ≤ a + (n : ℝ) * a))).trans (aux n)

set_option maxHeartbeats 1000000 in
-- The filled atlas and its metric realization must reduce to the very same chart weights.
/-- Fixed-radius bounds for the actual filling, uniform in the surface and all the cusp data. -/
theorem filled_fixed_radius_area (R : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ (root : FilledPoint C.lift.group),
        let X := sourcePointed C root
        letI : MetricSpace X := X.metric
        (∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ) →
        ∀ x : X, areaMeasure (actualWeight C) (ball x R) ≤ ENNReal.ofReal b := by
  obtain ⟨eps, heps, hinj⟩ := UniformInjectivity.actual_uniform_global_injectivity
  obtain ⟨K, hK, hcurv⟩ := actual_original_curvature_uniform
  obtain ⟨r, v, V, _, hr, hv, hV, _, _, hloc⟩ :=
    NetLowCount.uniform_local_analysis_proved K eps hK.le heps
  have hr' : 0 < (r : ℝ) := hr
  obtain ⟨b, hb, h⟩ := volume_budget hr' (show 0 < v * (r : ℝ) ^ 2 by positivity)
    (show 0 < V * (3 * (r : ℝ)) ^ 2 by positivity) R
  refine ⟨b, hb, ?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
  let : CompactSpace (FilledPoint C.lift.group) := normal_source_filling_compact C
  intro root
  let X := sourcePointed C root
  let G := sourceGeometry C root
  let : CompactSpace X := inferInstanceAs (CompactSpace (FilledPoint C.lift.group))
  let : ConnectedSpace X := inferInstanceAs (ConnectedSpace (FilledPoint C.lift.group))
  have hG : ∀ i z, letI := G.charts
      z ∈ (G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K := by
    intro i z hz
    exact hcurv Γ n C (chartBase C i) z hz
  have hX := hloc X G hG (hinj Γ n C)
  dsimp only
  intro seg
  refine h X seg (fun z ↦ (hX r hr ?_ z).1) ?_
  · exact le_mul_of_one_le_left hr.le (by norm_num)
  intro z
  have hh := (hX (3 * r) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) hr.le) z).2.1
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using hh

private theorem filled_graph_budget
    (R a : ℝ) (ha : 0 < a) :
    ∃ m : ℕ, ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ (root : FilledPoint C.lift.group),
        let X := sourcePointed C root
        letI : MetricSpace X := X.metric
        (∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ) →
        ∀ x : X, areaMeasure (actualWeight C) (ball x R) ≤ (m : ℝ≥0∞)*ENNReal.ofReal a := by
  obtain ⟨b, _, hBall⟩ := filled_fixed_radius_area R
  let m := ⌈b/a⌉₊
  refine ⟨m,?_⟩
  intro Γ n C root
  dsimp only
  intro seg x
  have hle : b ≤ (m:ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hB := hBall Γ n C root seg x
  change _ ≤ ENNReal.ofReal b at hB
  exact hB.trans ((ENNReal.ofReal_le_ofReal hle).trans_eq
    (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]))

set_option maxHeartbeats 1500000 in
-- Finite incidence filters use classical equality on the supplied vertex set.
open _root_.Classical in
/-- On any triangulation of the exact filled surface satisfying the
ordinary face diameter and area conditions, the physical cusp assignment
and incidence bound come from the very same ball-area comparison. -/
private theorem filled_packing.{u} (D a : ℝ) (ha : 0 < a) :
    ∃ d k : ℕ, ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ (root : FilledPoint C.lift.group),
        let X := sourcePointed C root
        letI : MetricSpace X := X.metric
        (∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ) →
        ∀ {I V : Type u} [Fintype I] [Fintype V] (G : SimpleGraph V) (verts : I → Fin 3 → V)
        (vertex : V → X) (face cell : I → Set X),
        (∀ i j, vertex (verts i j) ∈ face i) →
        (∀ p : X, ∃ i, p ∈ face i) →
        (∀ i, cell i ⊆ face i) →
        (∀ i, MeasurableSet (cell i)) →
        Pairwise (fun i j => Disjoint (cell i) (cell j)) →
        (∀ i, ENNReal.ofReal a ≤ areaMeasure (actualWeight C) (cell i)) →
        (∀ i p q, p ∈ face i → q ∈ face i → dist p q ≤ D) →
        (∀ v w, G.Adj v w → ∃ i j l, verts i j = v ∧ verts i l = w) →
        (∀ v, ∃ i j, verts i j = v) →
        (∀ v, ((Finset.univ : Finset I).filter (fun i => ∃ j, verts i j = v)).card ≤ d) ∧
        (∀ v, G.degree v ≤ 2*d) ∧
        (Fintype.card V : ℝ≥0∞) ≤ ENNReal.ofReal (3/a) * (areaMeasure (actualWeight C)) univ ∧
        (∀ i, (oldSupportCusps C (face i)).card ≤ k) ∧
        ∃ atFace : Fin C.atlas.count → I,
          (∀ j, newPoint C.lift.group (sourceCuspEquiv C j) ∈ face (atFace j)) ∧
          ∀ v, ((Finset.univ : Finset (Fin C.atlas.count)).filter
            (fun j => verts (atFace j) 0 = v)).card ≤ k := by
  obtain ⟨r,hr,hCusp⟩ := actual_n1_closed_cusp_packing
  let R := D+2*r+1
  obtain ⟨b, hb', hBall⟩ := filled_fixed_radius_area R
  have hb := hb'.le
  have hRadius : D+1 ≤ R := by dsimp [R]; linarith
  refine ⟨⌈b/a⌉₊,⌈b/capLowerMass⌉₊,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  intro root
  let X := sourcePointed C root
  let : MetricSpace X := X.metric
  dsimp only
  intro seg I V hI hV G verts vertex face cell hVert hCover hSub hMeas hDis hMass hDiam hEdge
    hVcover
  let vertSet (i : I) := Finset.univ.image (verts i)
  have hThree (i : I) : (vertSet i).card ≤ 3 :=
    (Finset.card_image_le).trans (by simp)
  have hVerts : ∀ i v, v ∈ vertSet i ↔ ∃ j, verts i j = v := by
    intro i v
    simp [vertSet]
  have hBall' (x : X) : areaMeasure (actualWeight C) (ball x R) ≤ ENNReal.ofReal b :=
    hBall Γ n C root seg x
  have hBox (x : X) : areaMeasure (actualWeight C) (ball x (D+1)) ≤ ENNReal.ofReal b :=
    (measure_mono (ball_subset_ball hRadius)).trans (hBall' x)
  have hFaces := packed_filled_triangle_incidence (areaMeasure (actualWeight C)) G vertSet vertex
    face cell (D+1) a b ha hb hBox hThree
    (fun v w h => by
      obtain ⟨i,j,k,hj,hk⟩ := hEdge v w h
      exact ⟨i,(hVerts i v).mpr ⟨j,hj⟩,(hVerts i w).mpr ⟨k,hk⟩⟩)
    hMeas hDis hMass (fun i v hv => by
      obtain ⟨j,rfl⟩ := (hVerts i v).mp hv
      exact ⟨hSub i,fun p hp => mem_ball.mpr ((hDiam i p (vertex (verts i j)) hp
        (hVert i j)).trans_lt (by linarith))⟩)
  have hSize := vertex_card_le_triangle_area (areaMeasure (actualWeight C)) cell vertSet a ha
    hMeas hDis hMass (fun v => by
      obtain ⟨i,j,hj⟩ := hVcover v
      exact ⟨i,(hVerts i v).mpr ⟨j,hj⟩⟩) hThree
  choose atFace hAt using fun j : Fin C.atlas.count =>
      hCover (newPoint C.lift.group (sourceCuspEquiv C j))
  let anchor (i : I) := vertex (verts i 0)
  let assign (j : Fin C.atlas.count) := verts (atFace j) 0
  have hCusp' := hCusp Γ n C root assign vertex anchor face D b hb hBall'
    (fun j => hDiam _ _ _ (hAt j) (hVert _ 0))
    (fun i p hp => hDiam _ _ _ hp (hVert i 0))
  refine ⟨?_,hFaces.2,hSize,hCusp'.2,atFace,hAt,hCusp'.1⟩
  intro v
  simpa only [hVerts] using hFaces.1 v

set_option maxHeartbeats 3000000 in
-- All face, graph, cusp and pullback certificates reduce on one physical surface.
/-- The N.3 Step 4 cutoff for the original graph, with no comparison hypothesis. -/
theorem actual_good_vertex_interpolation
    (R D : ℝ) (hR : 0 ≤ R) (_hD : 0 < D)
    (A L : NNReal) (hA : 0 < A) (hL : 0 < L) :
    ∃ h : SmoothCompactMetricTarget, OriginalGoodLipschitzCutoffConclusion h R D A L := by
  classical
  refine ⟨Classical.smooth_compact_metric_dictionary, ?_⟩
  let areaRef := Real.sqrt 3/4
  have hAreaRef : 0 < areaRef := by dsimp [areaRef]; positivity
  let a := ((A:ℝ)⁻¹^2)*areaRef
  let M := ((L:ℝ)^2)*areaRef
  have ha : 0 < a := by dsimp [a]; exact mul_pos (by positivity) hAreaRef
  have hM : 0 < M := by dsimp [M]; exact mul_pos (by positivity) hAreaRef
  obtain ⟨Rstar,_,hGraph⟩ := filled_cusp_graph_ball R hR
  obtain ⟨m,hm⟩ := filled_graph_budget (Rstar+D) a ha
  obtain ⟨dv,dc,hPack⟩ := filled_packing D a ha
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
  have hRef : MeasurableSet referenceTriangleInterior :=
    reference_triangle_interior_open.measurableSet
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
    hPack Γ n C root hSeg G verts vertex face cell (realized_triangle_vertices_on_face verts H hV)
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
      (fun x => hFull.symm ▸ mem_univ x) hSegment' a D ha hMass
      (fun i p hp q hq => hDiamFace i p q hp hq)
      m (hm Γ n C root hSeg o) (atFace j) (hAt j) 0 q hq i ⟨p,hp⟩
  have hLog := Real.log_le_log (Real.exp_pos z) hu
  rw [Real.log_exp] at hLog
  have hBudget : 4*((3*m:ℕ):ℝ) ≤ c*Real.log u := by
    have hh : 4*((3*m:ℕ):ℝ)/c ≤ Real.log u := by dsimp only [z] at hLog; linarith
    exact (div_le_iff₀ hc).mp hh |>.trans_eq (mul_comm _ _)
  exact resistance_good_vertex_original_locally_lipschitz_cutoff_of_log_budget
    C root G ρ verts (3*m) dv dc
    (triangle_edge_in_one_skeleton verts hInjective)
    (fun e _ => (triangle_edge_occurrences_le_faces verts hInjective e).trans (hTwo e))
    hDeg f hClosed hFull (fun _ _ _ _ h => realized_triangles_match_barycentric verts H h)
    A hInv hSegment' cell hOpen hCell hAE M c hM.le hc hAreaUpper hCusp S hPla
    u (hz.trans_le hLog) hBudget B hB hRes


end WP.V5.Spectral.PlanarCutoffs
