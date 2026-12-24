import Papers.WP.Proof.Local.JointCuspRootCount

/-! Intrinsic multiplicities for the filled sphere. The actual center charts
separate distinct filled cusps. Compactness of the reference triangle then
bounds the number assigned to each individual face, uniformly over all
admissible triangulations. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry
open Set Metric MeasureTheory Filter Function
open scoped UpperHalfPlane MatrixGroups ENNReal

open private reference_triangle_compact
  from Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledTriangulationFaces

set_option maxHeartbeats 2000000 in
-- This unfolds the normal metric through the countable atlas at the two centers.
/-- A uniform radius separates distinct original cusp centers. Every path
from one to another must leave the first center's own conformal chart. -/
theorem filled_cusp_centers_separated :
    ∃ r : ℝ, 0 < r ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      ∀ (root : FilledPoint C.lift.group), let X := sourcePointed C root
      let _ : MetricSpace X := X.metric
      ∀ i j : Fin n, i ≠ j →
        r ≤ dist (α := X) (newPoint C.lift.group (sourceCuspEquiv C (C.labels i)))
          (newPoint C.lift.group (sourceCuspEquiv C (C.labels j))) := by
  obtain ⟨m, M, hm, _, hb⟩ := fixed_centerWeight_bounds
  refine ⟨Real.sqrt m * capRadius, mul_pos (Real.sqrt_pos.mpr hm) capRadius_positive, ?_⟩
  intro Γ n C root X _inst i j hij
  let _ := C.discrete
  let _ := C.free
  let c := sourceCuspEquiv C (C.labels i)
  let d := sourceCuspEquiv C (C.labels j)
  let p := newPoint C.lift.group c
  let q := newPoint C.lift.group d
  have hcd : c ≠ d := (sourceCuspEquiv C).injective.ne (C.labels.injective.ne hij)
  obtain ⟨k, hk⟩ := chartBase_cover C p
  have heq : chartBase C k = p := by
    generalize chartBase C k = u at hk ⊢
    cases u with
    | inl u =>
      change p ∈ (oldInclusionPartial C.lift.group).target ∧ _ at hk
      rw [oldInclusionPartial_target] at hk
      obtain ⟨v, hv⟩ := hk.1
      exact False.elim (Sum.inl_ne_inr hv)
    | inr a =>
      change p ∈ (centerFilledChart C.lift.group a).source at hk
      rw [centerFilledChart_source] at hk
      exact congrArg (newPoint _) ((newPoint_mem_center_range _ c a).mp hk).symm
  have he : (actualAtlas C).chart k = centerFilledChart C.lift.group c := by
    change chartAt ℂ (chartBase C k) = _
    rw [heq]
    rfl
  have hp : p ∈ ((actualAtlas C).chart k).source := hk
  have h0 : (actualAtlas C).chart k p = 0 := by
    rw [he]
    let v : FillDisk := ⟨0, by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩
    have hv : centerChart C.lift.group c v = p := by simp [v, centerChart, p]
    rw [← hv]
    exact centerFilledChart_on_disk _ _ v
  have hr : capRadius < fillRadius :=
    cuspDiskRadius_strictMono normInnerCut_pos normInnerCut_lt_fillCut
  have hT : closedBall (((actualAtlas C).chart k) p) capRadius ⊆
      ((actualAtlas C).chart k).target := by
    rw [h0, he, centerFilledChart_target]
    intro z hz
    exact (show ‖z‖ ≤ capRadius by simpa using hz).trans_lt hr
  have hw : ∀ z ∈ closedBall (((actualAtlas C).chart k) p) capRadius,
      m ≤ (actualWeight C).weight k z := by
    rw [h0]
    intro z hz
    change m ≤ pointCoefficient C (chartBase C k) z
    rw [heq]
    exact (hb z ((show ‖z‖ ≤ capRadius by simpa using hz).trans hr.le)).1
  have hout : q ∉ ((actualAtlas C).chart k).symm ''
      ball (((actualAtlas C).chart k) p) capRadius := by
    rintro ⟨z, hz, hzq⟩
    have hx := ((actualAtlas C).chart k).map_target (hT (ball_subset_closedBall hz))
    rw [hzq, he, centerFilledChart_source] at hx
    exact hcd ((newPoint_mem_center_range _ d c).mp hx).symm
  have h := original_intrinsicEDist_lower_outside_chart (actualWeight C) k hp
    capRadius_positive hm.le hT hw hout
  have hs := (sourceGeometry C root).metric_eq p q
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp (h.trans_eq hs.symm)

private def refCoord (p : referenceTriangle) := Complex.equivRealProdCLM.symm p.val

private theorem refCoord_dist (p q : referenceTriangle) :
    dist (refCoord p) (refCoord q) = ‖Complex.equivRealProdCLM.symm (p.val - q.val)‖ := by
  rw [dist_eq_norm, map_sub]
  rfl

private theorem refCoord_compact : IsCompact (range refCoord) := by
  have h : range refCoord = Complex.equivRealProdCLM.symm '' referenceTriangle := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, p.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  rw [h]
  exact reference_triangle_compact.image Complex.equivRealProdCLM.symm.continuous

/-- A finite color for points of a face, such that two points in the
same color have images at distance less than the center separation. -/
private theorem triangle_net (L : NNReal) (hL : 0 < L) (r : ℝ) (hr : 0 < r) :
    ∃ (U : Finset ℂ) (color : referenceTriangle → U), ∀ p q,
      color p = color q → (L : ℝ) * dist (refCoord p) (refCoord q) < r := by
  let t := r / 2 / (L : ℝ)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨U, hU⟩ := refCoord_compact.elim_finite_subcover (fun z : ℂ => ball z t)
    (fun _ => isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z, mem_ball_self ht⟩)
  have hall (p : referenceTriangle) : ∃ z : U, dist (refCoord p) z.val < t := by
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hU (mem_range_self p))
    obtain ⟨h, he⟩ := mem_iUnion.mp hz
    exact ⟨⟨z, h⟩, mem_ball.mp he⟩
  choose color hc using hall
  refine ⟨U, color, ?_⟩
  intro p q hpq
  have h1 := hc p
  rw [hpq] at h1
  have h2 := dist_triangle_right (refCoord p) (refCoord q) (color q).val
  have h3 : dist (refCoord p) (refCoord q) < t + t :=
    h2.trans_lt (add_lt_add h1 (hc q))
  have h4 : (L : ℝ) * (t + t) = r := by
    unfold t
    field_simp
    ring
  exact (mul_lt_mul_of_pos_left h3 (by positivity : 0 < (L : ℝ))).trans_eq h4

open _root_.Classical in
/-- If the centers are separated then the given uniform degree bound
controls the number sent to each vertex. A fixed face is identified by
its vertex set, which lies in the closed combinatorial neighborhood. -/
private theorem separated_triangle_assignment {L : NNReal} {r : ℝ}
    (U : Finset ℂ) (color : referenceTriangle → U)
    (hc : ∀ p q, color p = color q → (L : ℝ) * dist (refCoord p) (refCoord q) < r)
    {n d : ℕ} {X : ProperPointedMeasured} {A : NNReal} {D : ℝ}
    (T : ClosedSurfaceTriangulation X A L D)
    (center : Fin n → X) (hsep : ∀ i j, i ≠ j → r ≤ dist (center i) (center j))
    (atFace : Fin n → T.Face)
    (hat : ∀ j, center j ∈ range (realizedTriangleFace T.vertices T.homeomorph (atFace j))) :
    letI := T.vertexFinite
    (∀ v, (triangleOneSkeleton T.vertices).degree v ≤ d) →
    ∀ v, (Finset.univ.filter (fun j => T.vertices (atFace j) 0 = v)).card ≤
      2 ^ (d + 1) * U.card := by
  let _ := T.vertexFinite
  intro hdeg v
  choose p hp using hat
  let G := triangleOneSkeleton T.vertices
  let N := insert v (G.neighborFinset v)
  let faces (i : T.Face) := Finset.univ.image (T.vertices i)
  let code (j : Fin n) := (faces (atFace j), (color (p j)).val)
  have hinj : Function.Injective code := by
    intro i j hij
    have he : atFace i = atFace j := T.faceDistinct (congrArg Prod.fst hij)
    have ht : color (p i) = color (p j) := Subtype.ext (congrArg Prod.snd hij)
    by_contra hne
    have h := hsep i j hne
    rw [← hp i, ← hp j, he] at h
    have h' := h.trans (T.forwardDist (atFace j) (p i) (p j))
    rw [← refCoord_dist] at h'
    exact (hc _ _ ht).not_ge h'
  refine le_trans (b := (N.powerset ×ˢ U).card)
    (Finset.card_le_card_of_injOn code ?_ hinj.injOn) ?_
  · intro j hj
    have hv := (Finset.mem_filter.mp hj).2
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, (color (p j)).property⟩
    intro y hy
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases hb : b = 0
    · exact Finset.mem_insert.mpr (.inl (hb ▸ hv))
    · apply Finset.mem_insert_of_mem
      apply (G.mem_neighborFinset _ _).mpr
      rw [← hv]
      exact triangle_one_skeleton_adj T.vertices T.vertexDistinct (atFace j) 0 b (Ne.symm hb)
  · have hn : N.card ≤ d + 1 := (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (hdeg v) 1)
    rw [Finset.card_product, Finset.card_powerset]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn)

open _root_.Classical in
/-- Uniform multiplicity at the vertex selected by taking corner zero of
any incident triangle. The result holds simultaneously for all choices of
the containing triangle at each physical cusp. -/
theorem actual_cusp_multiplicity_of_degree (L : NNReal) (hL : 0 < L) (d : ℕ) :
    ∃ K : ℕ, ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      ∀ (root : FilledPoint C.lift.group) (A : NNReal) (D : ℝ)
      (T : ClosedSurfaceTriangulation (sourcePointed C root) A L D),
      letI : MetricSpace (sourcePointed C root) := (sourcePointed C root).metric
      letI := T.vertexFinite
      (∀ v, (triangleOneSkeleton T.vertices).degree v ≤ d) →
      ∀ atFace : Fin n → T.Face,
        (∀ i, newPoint C.lift.group (sourceCuspEquiv C (C.labels i)) ∈
          range (realizedTriangleFace T.vertices T.homeomorph (atFace i))) →
        ∀ v, (Finset.univ.filter (fun i => T.vertices (atFace i) 0 = v)).card ≤ K := by
  obtain ⟨r, hr, hsep⟩ := filled_cusp_centers_separated
  obtain ⟨U, color, hc⟩ := triangle_net L hL r hr
  refine ⟨2 ^ (d + 1) * U.card, ?_⟩
  intro Γ n C root A D T hdeg atFace hat
  exact separated_triangle_assignment U color hc T
    (fun i => newPoint C.lift.group (sourceCuspEquiv C (C.labels i)))
    (hsep Γ n C root) atFace hat hdeg

/-! Local area estimates for vertex stars. A single surface-independent
quadratic area constant suffices on a radius that may depend on the vertex. -/

open private chart_metric_window from Papers.WP.Proof.Local.JointCuspRootCount
open private reference_barycentric_nonneg
  from Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledTriangulationFaces

/-- Normalized area in sufficiently small balls around each point. -/
theorem quadratic_area_near_point {X : ProperPointedMeasured}
    (g : ConformalRealization X) (x : X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      X.measure (ball x r) ≤ ENNReal.ofReal (2 * Real.pi * r ^ 2) := by
  let _ := g.charts
  let i := chartIndex g.atlas x
  let e := g.atlas.chart i
  have hx : x ∈ e.source := chartIndex_mem _ _
  obtain ⟨U, m, b, hz, hU, hm, hb, hmb, _, hd⟩ :=
    chart_metric_window g i (1 / 2) (by norm_num) (e x) (e.map_source hx)
  have hN : e.source ∩ e ⁻¹' U ∈ nhds x := inter_mem (e.open_source.mem_nhds hx)
    (e.continuousAt hx (hU.mem_nhds hz))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrδ
  let S := e '' ball x r
  have hS (y : X) (hy : y ∈ ball x r) : y ∈ e.source ∧ e y ∈ U :=
    hsub (ball_subset_ball hrδ hy)
  have hsu : S ⊆ U := image_subset_iff.mpr (fun _ hy => (hS _ hy).2)
  have hrs : 0 < r / Real.sqrt m := by positivity
  have hsmall : S ⊆ ball (e x) (r / Real.sqrt m) := by
    rintro _ ⟨y, hy, rfl⟩
    have h := (hd (e y) (hS y hy).2 (e x) hz).1
    rw [e.left_inv (hS y hy).1, e.left_inv hx] at h
    exact mem_ball.mpr ((lt_div_iff₀' (by positivity)).mpr (h.trans_lt (mem_ball.mp hy)))
  have harea := planeArea_image_le (s := S) (f := id) (g := e.symm) injective_id.injOn
    (Real.sqrt_nonneg b) (fun p hp q hq => (hd p (hsu hp) q (hsu hq)).2)
  have heq : e.symm '' S = ball x r :=
    e.leftInvOn.image_image' (fun _ hy => (hS _ hy).1)
  rw [heq, Real.sq_sqrt hb.le, image_id, planeArea_complex] at harea
  rw [g.measure_eq_planeArea]
  refine harea.trans ((mul_le_mul' le_rfl (measure_mono hsmall)).trans ?_)
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hrs.le,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hb.le]
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow, Real.sq_sqrt hm.le]
  have hratio : b / m ≤ 2 := (div_le_iff₀ hm).mpr (by linarith)
  calc
    _ = b / m * (Real.pi * r ^ 2) := by ring
    _ ≤ 2 * (Real.pi * r ^ 2) := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

private def cornerScale (p q : referenceTriangle) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    referenceTriangle := by
  let f := (1 - t) • p.val + t • q.val
  have hlin (x y b : ℝ) (hx : x ≤ b) (hy : y ≤ b) :
      (1 - t) * x + t * y ≤ b := by
    nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hy ht.le]
  have hp1 := p.property.1
  have hp2 := p.property.2
  have hq1 := q.property.1
  have hq2 := q.property.2
  refine ⟨f, ?_⟩
  change (1 - t) * p.val.1 + t * q.val.1 ∈ Icc 0 (Real.sqrt 3 / 2) ∧
    (1 - t) * p.val.2 + t * q.val.2 ∈ Icc
      (((1 - t) * p.val.1 + t * q.val.1) / Real.sqrt 3)
      (1 - ((1 - t) * p.val.1 + t * q.val.1) / Real.sqrt 3)
  constructor
  · exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hp1.1) (mul_nonneg ht.le hq1.1),
      hlin _ _ _ hp1.2 hq1.2⟩
  constructor
  · have h := add_le_add (mul_le_mul_of_nonneg_left hp2.1 (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left hq2.1 ht.le)
    exact (by ring : _ = (1 - t) * (p.val.1 / Real.sqrt 3) +
      t * (q.val.1 / Real.sqrt 3)).trans_le h
  · have h := add_le_add (mul_le_mul_of_nonneg_left hp2.2 (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left hq2.2 ht.le)
    refine h.trans_eq ?_
    ring

private theorem cornerScale_mem (p q : referenceTriangle) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hq : q ∈ referenceTriangleInterior) :
    cornerScale p q t ht ht' ∈ referenceTriangleInterior := by
  intro j
  have he : referenceBarycentric (cornerScale p q t ht ht').val j =
      (1 - t) * referenceBarycentric p.val j + t * referenceBarycentric q.val j := by
    fin_cases j <;> simp [cornerScale, referenceBarycentric] <;> ring
  rw [he]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr ht') (reference_barycentric_nonneg p j)) (mul_pos ht (hq j))

private theorem cornerScale_dist (p q u : referenceTriangle) (t : ℝ) (ht : 0 < t)
    (ht' : t ≤ 1) :
    dist (refCoord (cornerScale p q t ht ht')) (refCoord (cornerScale p u t ht ht')) =
      t * dist (refCoord q) (refCoord u) := by
  rw [refCoord_dist, refCoord_dist]
  change ‖Complex.equivRealProdCLM.symm
    ((1 - t) • p.val + t • q.val - ((1 - t) • p.val + t • u.val))‖ = _
  rw [add_sub_add_left_eq_sub, ← smul_sub, map_smul, norm_smul, Real.norm_of_nonneg ht.le]

private theorem corner_area {X : ProperPointedMeasured} (g : SmoothRealization X)
    {A L : NNReal} {D : ℝ} (T : ClosedSurfaceTriangulation X A L D)
    (i : T.Face) (hA : 0 < A) (hL : 0 < L)
    {x : X} (hxi : x ∈ range (realizedTriangleFace T.vertices T.homeomorph i))
    {B : ℝ} (hb : ∀ p q, dist (refCoord q) (refCoord p) < B)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ENNReal.ofReal (((A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)) * t ^ 2) ≤
      X.measure ((realizedTriangleFace T.vertices T.homeomorph i '' referenceTriangleInterior) ∩
        ball x ((L : ℝ) * B * t)) := by
  obtain ⟨p, rfl⟩ := hxi
  let f := realizedTriangleFace T.vertices T.homeomorph i
  let a (q : referenceTriangle) := cornerScale p q t ht ht'
  have ha : a p = p := by
    apply Subtype.ext
    change (1 - t) • p.val + t • p.val = p.val
    rw [← add_smul, sub_add_cancel, one_smul]
  have hsub : f '' (a '' referenceTriangleInterior) ⊆ f '' referenceTriangleInterior ∩
      ball (f p) ((L : ℝ) * B * t) := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨⟨_, cornerScale_mem p q t ht ht' hq, rfl⟩, mem_ball.mpr ?_⟩
    have h := T.forwardDist i (a q) (a p)
    rw [← refCoord_dist, cornerScale_dist p q p, ha] at h
    refine h.trans_lt ?_
    rw [mul_assoc, mul_comm B]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hb p q) ht) (by positivity)
  have hfm : MeasurableSet (a '' referenceTriangleInterior) := by
    have ha' : Function.Injective a := by
      intro q u he
      have h : dist (refCoord (a q)) (refCoord (a u)) = 0 := by rw [he, dist_self]
      rw [cornerScale_dist p q u] at h
      exact Subtype.ext (Complex.equivRealProdCLM.symm.injective
        (dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht.ne')))
    let _ : CompactSpace referenceTriangle :=
      isCompact_iff_compactSpace.mp reference_triangle_compact
    have hcont : Continuous a := continuous_induced_rng.mpr (by
      change Continuous (fun q : referenceTriangle => (1 - t) • p.val + t • q.val)
      fun_prop)
    exact reference_triangle_interior_open.measurableSet.image_of_continuousOn_injOn
      hcont.continuousOn ha'.injOn
  have harea := (actual_bilipschitz_face_area X g f A L hA hL
    (T.inverseDist i) (T.forwardDist i) _ hfm).1
  have hs : Subtype.val '' (a '' referenceTriangleInterior) =
      AffineMap.homothety p.val t '' (Subtype.val '' referenceTriangleInterior) := by
    rw [image_image, image_image]
    apply image_congr
    intro q _
    change (1 - t) • p.val + t • q.val =
      AffineMap.homothety p.val t q.val
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
    abel
  have harr : (volume : Measure (ℝ × ℝ)) (Subtype.val '' (a '' referenceTriangleInterior)) =
      ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (Real.sqrt 3 / 4) := by
    rw [hs, ← hausdorffMeasure_prod_real,
      hausdorffMeasure_homothety_image (by norm_num) _ ht.ne',
      hausdorffMeasure_prod_real, reference_triangle_interior_area]
    rw [NNReal.rpow_two, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow,
      ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_of_nonneg ht.le,
      ENNReal.ofReal_pow ht.le]
  rw [harr] at harea
  refine le_trans ?_ (harea.trans (measure_mono hsub))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by ac_rfl)

open _root_.Classical in
/-- Every bilipschitz triangulation of a realized conformal surface has
uniformly bounded degree. This uses the local coordinate comparison at
a vertex and the area of an arbitrarily small scaled corner in each
incident triangle. A global area comparison theorem is unnecessary. -/
theorem actual_degree_bound (A L : NNReal) (hA : 0 < A) (hL : 0 < L) :
    ∃ d : ℕ, ∀ (X : ProperPointedMeasured) (_g : SmoothRealization X) (D : ℝ)
      (T : ClosedSurfaceTriangulation X A L D),
      letI := T.vertexFinite
      ∀ v, (triangleOneSkeleton T.vertices).degree v ≤ d := by
  obtain ⟨M, hM⟩ := refCoord_compact.isBounded.exists_pos_norm_le
  let B := 2 * M + 1
  have hB : 0 < B := by unfold B; have := hM.1; positivity
  have hb (p q : referenceTriangle) : dist (refCoord q) (refCoord p) < B := by
    unfold B
    linarith [dist_le_norm_add_norm (refCoord q) (refCoord p), hM.2 _ (mem_range_self p),
      hM.2 _ (mem_range_self q)]
  let R := (L : ℝ) * B
  let a := (A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)
  have ha : 0 < a := by unfold a; positivity
  have hR : 0 < R := by unfold R; positivity
  refine ⟨2 * ⌈2 * Real.pi * R ^ 2 / a⌉₊, ?_⟩
  intro X g D T v
  let _ := T.vertexFinite
  let _ := T.faceFinite
  let verts (i : T.Face) := Finset.univ.image (T.vertices i)
  have hedge : ∀ u w, (triangleOneSkeleton T.vertices).Adj u w →
      ∃ i, u ∈ verts i ∧ w ∈ verts i := by
    rintro u w ⟨_, i, j, k, rfl, rfl⟩
    exact ⟨i, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  apply (degree_le_twice_incident_triangle_count _ verts
    (fun _ => Finset.card_image_le.trans (by simp)) hedge v).trans
  apply Nat.mul_le_mul_left
  let F := Finset.univ.filter (fun i => v ∈ verts i)
  let x := realizedTriangleVertex T.vertices T.homeomorph T.vertexCover v
  obtain ⟨δ, hδ, harea⟩ := quadratic_area_near_point g.toConformalRealization x
  let t := min 1 (δ / R)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have hrδ : R * t ≤ δ := (le_div_iff₀' hR).mp (min_le_right _ _)
  let f := realizedTriangleFace T.vertices T.homeomorph
  let S (i : F) := (f i.val '' referenceTriangleInterior) ∩ ball x (R * t)
  have hlow (i : F) : ENNReal.ofReal (a * t ^ 2) ≤ X.measure (S i) := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp i.property).2
    have hmem := realized_triangle_vertices_on_face T.vertices T.homeomorph T.vertexCover i.val j
    rw [hj] at hmem
    exact corner_area g T i.val hA hL hmem hb ht ht'
  have hm (i : F) : MeasurableSet (S i) :=
    ((realized_triangle_interior_open T.vertices T.homeomorph T.vertexDistinct
      T.faceDistinct i.val).inter isOpen_ball).measurableSet
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact (realized_triangle_interiors_disjoint T.vertices T.homeomorph T.vertexDistinct
      T.faceDistinct (show i.val ≠ j.val from fun e => hij (Subtype.ext e))).mono
        inter_subset_left inter_subset_left
  have hh := (finite_disjoint_cell_count X.measure S (ball x (R * t)) (a * t ^ 2)
    hm hd (fun _ => inter_subset_right) hlow).trans (harea _ (mul_pos hR ht) hrδ)
  rw [Fintype.card_coe, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)] at hh
  have he := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have hf : (F.card : ℝ) ≤ 2 * Real.pi * R ^ 2 / a := by
    apply (le_div_iff₀ ha).mpr
    apply le_of_mul_le_mul_right _ (pow_pos ht 2)
    convert he using 1 <;> ring
  exact_mod_cast hf.trans (Nat.le_ceil _)

/-- Every physical center belongs to a face, with no need for measurable
or equivariant choices of faces. -/
theorem triangle_center_selection {X : ProperPointedMeasured} {A L : NNReal} {D : ℝ}
    (T : ClosedSurfaceTriangulation X A L D) {n : ℕ} (p : Fin n → X) :
    ∃ atFace : Fin n → T.Face, ∀ i,
      p i ∈ range (realizedTriangleFace T.vertices T.homeomorph (atFace i)) := by
  have h := realized_triangle_faces_cover T.vertices T.homeomorph
  have hall (i : Fin n) : ∃ f, p i ∈ range (realizedTriangleFace T.vertices T.homeomorph f) :=
    mem_iUnion.mp (h.symm ▸ mem_univ _)
  exact Classical.axiomOfChoice hall

open _root_.Classical in
/-- Uniform deterministic incidence and multiplicity bounds on the actual
filled surface. These estimates apply to all choices of an incident face
for a center and do not use a global curvature comparison. -/
theorem actual_degree_and_cusp_assignment (A L : NNReal) (hA : 0 < A) (hL : 0 < L) :
    ∃ d K : ℕ, ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      ∀ (root : FilledPoint C.lift.group) (D : ℝ)
      (T : ClosedSurfaceTriangulation (sourcePointed C root) A L D),
      letI : MetricSpace (sourcePointed C root) := (sourcePointed C root).metric
      letI := T.vertexFinite
      (∀ v, (triangleOneSkeleton T.vertices).degree v ≤ d) ∧
      ∃ atFace : Fin n → T.Face,
        (∀ i, newPoint C.lift.group (sourceCuspEquiv C (C.labels i)) ∈
          range (realizedTriangleFace T.vertices T.homeomorph (atFace i))) ∧
        ∀ v, (Finset.univ.filter (fun i => T.vertices (atFace i) 0 = v)).card ≤ K := by
  obtain ⟨d, hdeg⟩ := actual_degree_bound A L hA hL
  obtain ⟨K, hmult⟩ := actual_cusp_multiplicity_of_degree L hL d
  refine ⟨d, K, ?_⟩
  intro Γ n C root D T
  have hd := hdeg _ (sourceGeometry C root) D T
  obtain ⟨atFace, hat⟩ := triangle_center_selection T
    (fun i => newPoint C.lift.group (sourceCuspEquiv C (C.labels i)))
  exact ⟨hd, atFace, hat, hmult Γ n C root A D T hd atFace hat⟩

end WP.V5.Spectral.PlanarCutoffs

end

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.External.HyperbolicPacking
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.SourceCuspFilling
open Set MeasureTheory
open scoped ENNReal
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀

namespace WP.V5.Spectral.PlanarCutoffs

set_option maxHeartbeats 3000000 in
-- Unfold the physical source and its filled metric in the face incidence condition.
open _root_.Classical in
/-- The original Step 2 count, including the actual assignment of each filled
cusp center to a vertex of a face containing it. Once a triangulation of the
prescribed quality is given, only the paper's finite planar graph theorem
enters the comparison. The constants are uniform in n and the root. -/
theorem joint_cusp_root_count (hGGN : WP.V5.CuspOpening.PlanarResistanceCountComparison)
    (A L : NNReal) (hA : 0 < A) (hL : 0 < L) :
    ∃ (K : ℕ) (c B : ℝ), 0 < c ∧ 0 < B ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n)
      (p : ∀ X, FilledWPSphere (W₀) hs X) (D : ℝ)
      (T : ∀ X, ClosedSurfaceTriangulation (jointFilledSphere hs X (p X)) A L D),
      let _ (X : (G₀).Moduli 0 n (fun _ => 0)) : Fintype (T X).Vertex := (T X).vertexFinite
      ∃ atFace : ∀ X, Fin n → (T X).Face,
        (∀ X i, let C := ((W₀).typeData 0 n hs).sourceCusps X
          newPoint C.lift.group (sourceCuspEquiv C (C.labels i)) ∈
          range (realizedTriangleFace (T X).vertices (T X).homeomorph (atFace X i))) ∧
        ∀ u : ℝ, 1 ≤ u →
        let bad := fun X => resistanceFailureVertices (triangleOneSkeleton (T X).vertices) c u
        let rate := ENNReal.ofReal (c⁻¹ * resistanceFailureRate u)
        let cost := (n : ℝ≥0∞)⁻¹ * (((K : ℝ≥0∞) * rate) *
          ∫⁻ X, (Fintype.card (T X).Vertex : ℝ≥0∞) ∂wpProbability (G₀) 0 n)
        meanBadLabelFraction (wpProbability (G₀) 0 n) n
          (fun X i => (T X).vertices (atFace X i) 0 ∈ bad X) ≤ cost ∧
        cost ≤ ENNReal.ofReal (3 / ((A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)) *
          B * (K * c⁻¹) * resistanceFailureRate u) := by
  obtain ⟨d, K, hspec⟩ := actual_degree_and_cusp_assignment A L hA hL
  obtain ⟨c, B, hc, hB, hmean⟩ := joint_cusp_count_of_planar_resistance hGGN d K A hA
  refine ⟨K, c, B, hc, hB, ?_⟩
  intro n hn hs p D T _inst
  have hp (X) := hspec _ _ (((W₀).typeData 0 n hs).sourceCusps X) (p X) D (T X)
  choose atFace hat hmult using fun X => (hp X).2
  exact ⟨atFace, hat, hmean n hn hs p L D T
    (fun X i => (T X).vertices (atFace X i) 0) hL (fun X => (hp X).1) hmult⟩

end WP.V5.Spectral.PlanarCutoffs

end

/-! Control of finite-radius balls by an admissible triangulation and
minimizing segments. No ambient comparison of curvature and volume is used. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

variable {X : ProperPointedMeasured} {A L : NNReal} {D : ℝ}
    (T : ClosedSurfaceTriangulation X A L D)

private theorem indicator_slope_le (a b c : ℝ) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    (Real.sqrt (affineTriangleSlopeSq a b c)).toNNReal ≤ 3 := by
  apply (Real.toNNReal_le_iff_le_coe.mpr _)
  rw [NNReal.coe_ofNat]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  rw [affineTriangleSlopeSq, div_pow, Real.sq_sqrt (by norm_num)]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> norm_num

open _root_.Classical in
private theorem incidence_bound {d : ℕ} :
    letI := T.vertexFinite
    letI := T.faceFinite
    (∀ v, (triangleOneSkeleton T.vertices).degree v ≤ d) →
    ∀ v, (Finset.univ.filter (fun i => ∃ j, T.vertices i j = v)).card ≤ 2 ^ (d + 1) := by
  let _ := T.vertexFinite
  let _ := T.faceFinite
  intro hdeg v
  let G := triangleOneSkeleton T.vertices
  let N := insert v (G.neighborFinset v)
  have hn : N.card ≤ d + 1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (hdeg v) 1)
  refine le_trans (b := N.powerset.card)
    (Finset.card_le_card_of_injOn _ ?_ T.faceDistinct.injOn) ?_
  · intro i hi
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
    apply Finset.mem_powerset.mpr
    intro w hw
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hw
    by_cases hb : b = a
    · exact Finset.mem_insert.mpr (.inl (hb ▸ ha))
    · apply Finset.mem_insert_of_mem
      apply (G.mem_neighborFinset _ _).mpr
      rw [← ha]
      exact triangle_one_skeleton_adj T.vertices T.vertexDistinct i a b (Ne.symm hb)
  · rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) hn

open _root_.Classical in
private theorem one_ring_control
    (hseg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)
    (F : Finset T.Face) :
    letI := T.faceFinite
    let B := F.biUnion fun i => Finset.univ.image (T.vertices i)
    let face := fun i => range (realizedTriangleFace T.vertices T.homeomorph i)
    ∀ x ∈ ⋃ i ∈ F, face i, ∀ y : X, 3 * (A : ℝ) * dist x y < 1 →
      y ∈ ⋃ i ∈ trianglesMeeting T.vertices B, face i := by
  let _ := T.faceFinite
  let _ := T.vertexFinite
  intro B face x hx y hxy
  let f (v : T.Vertex) : ℝ := if v ∈ B then 1 else 0
  let e := realizedTriangleFace T.vertices T.homeomorph
  have hwhole := realized_triangle_faces_cover T.vertices T.homeomorph
  obtain ⟨u, hu, hL⟩ := exists_glued_affine_face_interpolant e T.vertices f hwhole
    (fun _ _ _ _ h => realized_triangles_match_barycentric _ _ h) A T.inverseDist
  have hf (v : T.Vertex) : f v = 0 ∨ f v = 1 := by unfold f; split <;> simp
  have hul : LipschitzWith (A * 3) u := by
    refine lipschitz_of_finite_closed_geodesic_cover face
      (realized_triangle_face_closed _ _ ) hwhole u _ ?_ ?_
    · intro i
      exact (hL i).weaken (mul_le_mul' le_rfl
        (indicator_slope_le _ _ _ (hf _) (hf _) (hf _)))
    · intro a b
      obtain ⟨γ, hγ, h0, h1, hd⟩ := hseg a b
      exact ⟨γ, hγ, h0, h1, fun s hs t ht => (hd s hs t ht).le⟩
  have hux : u x = 1 := by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨hi, p, rfl⟩ := mem_iUnion.mp hxi
    have h (j : Fin 3) : f (T.vertices i j) = 1 :=
      ite_eq_left (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    rw [hu]
    norm_num [h, affineTriangleCutoff]
  have hy : y ∈ ⋃ i, range (e i) := hwhole.symm ▸ mem_univ _
  obtain ⟨i, p, rfl⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨?_, p, rfl⟩⟩
  by_contra h
  have huz : u (e i p) = 0 := (hu i p).trans
    (affine_face_zero_outside_support T.vertices B f (fun _ hv => ite_eq_right hv) i h p.val)
  have hd := hul.dist_le_mul x (e i p)
  rw [hux, huz, Real.dist_eq, sub_zero, abs_one, NNReal.coe_mul, NNReal.coe_ofNat,
    mul_comm (A : ℝ)] at hd
  exact hxy.not_ge hd

private theorem step_along_segment (hseg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)
    (x y : X) (K : ℝ) (n : ℕ) (h : K * dist x y ≤ ((n : ℝ) + 1) / 2) :
    ∃ z : X, K * dist x z ≤ (n : ℝ) / 2 ∧ K * dist z y ≤ 1 / 2 := by
  obtain ⟨γ, _, h0, h1, hd⟩ := hseg x y
  let t := (n : ℝ) / (n + 1)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    unfold t
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have ho := hd t ht 0 (by simp)
  have hi := hd t ht 1 (by simp)
  rw [h0, sub_zero, abs_of_nonneg ht.1, dist_comm] at ho
  rw [h1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at hi
  refine ⟨γ t, ?_, ?_⟩
  · rw [ho, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h ht.1).trans_eq (by unfold t; field_simp)
  · rw [hi, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.2)).trans_eq ?_
    unfold t
    field_simp
    ring

open _root_.Classical in
private theorem face_cover_by_expansion (hA : 0 < A) {d : ℕ}
    (hseg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)
    (x : X) (n : ℕ) :
    letI := T.vertexFinite
    (∀ v, (triangleOneSkeleton T.vertices).degree v ≤ d) →
    ∃ F : Finset T.Face, F.card ≤ (2 ^ (d + 1) * 3) ^ n ∧
      ∀ y : X, 3 * (A : ℝ) * dist x y ≤ (n : ℝ) / 2 →
        y ∈ ⋃ i ∈ F, range (realizedTriangleFace T.vertices T.homeomorph i) := by
  let _ := T.vertexFinite
  let _ := T.faceFinite
  intro hdeg
  induction n with
  | zero =>
    have hx : x ∈ ⋃ i, range (realizedTriangleFace T.vertices T.homeomorph i) :=
      (realized_triangle_faces_cover T.vertices T.homeomorph).symm ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine ⟨{i}, by simp, ?_⟩
    intro y hy
    have hxy : dist x y ≤ 0 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 3 * (A : ℝ))
      simpa using hy
    rw [← dist_eq_zero.mp (le_antisymm hxy dist_nonneg)]
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_singleton_self i, hi⟩⟩
  | succ n ih =>
    obtain ⟨F, hF, hcover⟩ := ih
    let B := F.biUnion fun i => Finset.univ.image (T.vertices i)
    have hb : B.card ≤ F.card * 3 := by
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _i ∈ F, 3 := Finset.sum_le_sum (fun _ _ =>
          Finset.card_image_le.trans (by simp))
        _ = _ := by simp
    refine ⟨trianglesMeeting T.vertices B, ?_, ?_⟩
    · apply (triangles_meeting_card _ B _ (incidence_bound T hdeg)).trans
      apply (Nat.mul_le_mul_left _ hb).trans
      apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hF)).trans
      rw [pow_succ _ n]
      exact le_of_eq (by ac_rfl)
    · intro y hy
      rw [Nat.cast_succ] at hy
      obtain ⟨z, hz, hzy⟩ := step_along_segment hseg x y _ n hy
      exact one_ring_control T hseg F z (hcover z hz) y (by linarith)

open _root_.Classical in
/-- The mass bound at any fixed finite radius follows by expanding
successive vertex stars along segments and charging whole face areas. -/
theorem triangle_ball_growth (A L : NNReal) (hA : 0 < A) (hL : 0 < L)
    (d : ℕ) (R : ℝ) (_hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ProperPointedMeasured) (_g : SmoothRealization Y)
      (D : ℝ) (T : ClosedSurfaceTriangulation Y A L D),
      letI := T.vertexFinite
      (∀ v, (triangleOneSkeleton T.vertices).degree v ≤ d) →
      (∀ x y : Y, ∃ γ : ℝ → Y, IsN1MinimizingSegment x y γ) →
      BiLipschitzFaceAreaComparison →
      ∀ x : Y, Y.measure (ball x R) ≤ ENNReal.ofReal C := by
  let n := ⌈2 * (3 * (A : ℝ) * R)⌉₊
  let N := (2 ^ (d + 1) * 3) ^ n
  let a := (L : ℝ) ^ 2 * (Real.sqrt 3 / 4)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(N : ℕ) * a, by positivity, ?_⟩
  intro Y g D T hdeg hseg hcomp x
  let _ := T.vertexFinite
  let _ := T.faceFinite
  obtain ⟨F, hF, hc⟩ := face_cover_by_expansion T hA hseg x n hdeg
  let U (i : T.Face) := range (realizedTriangleFace T.vertices T.homeomorph i)
  have hsub : ball x R ⊆ ⋃ i ∈ F, U i := by
    intro y hy
    apply hc
    have hd := mul_le_mul_of_nonneg_left (mem_ball.mp hy).le
      (show 0 ≤ 3 * (A : ℝ) by positivity)
    rw [dist_comm] at hd
    exact hd.trans (by linarith [show 2 * (3 * (A : ℝ) * R) ≤ (n : ℝ) from Nat.le_ceil _])
  have hface (i : T.Face) : Y.measure (U i) ≤ ENNReal.ofReal a := by
    have hh := (hcomp _ g _ _ _ hA hL (T.inverseDist i) (T.forwardDist i)
      univ MeasurableSet.univ).2
    have hv : Subtype.val '' (univ : Set referenceTriangle) = referenceTriangle := by
      ext
      simp
    rw [hv, reference_triangle_area, ← ENNReal.ofReal_mul (by positivity), image_univ] at hh
    exact hh
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (s := F) (fun i _ => hface i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  exact mul_le_mul' (by exact_mod_cast hF) le_rfl


/-- A fixed-radius ball budget for any admissible geodesic triangulation. -/
theorem triangulated_ball_bound (A L : NNReal) (hA : 0 < A) (hL : 0 < L)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ProperPointedMeasured) (_g : SmoothRealization Y)
      (D : ℝ) (_T : ClosedSurfaceTriangulation Y A L D),
      (∀ x y : Y, ∃ γ : ℝ → Y, IsN1MinimizingSegment x y γ) →
      ∀ x : Y, Y.measure (ball x R) ≤ ENNReal.ofReal C := by
  obtain ⟨d, hdeg⟩ := actual_degree_bound A L hA hL
  obtain ⟨C, hC, hball⟩ := triangle_ball_growth A L hA hL d R hR
  exact ⟨C, hC, fun Y g D T hseg =>
    hball Y g D T (hdeg Y g D T) hseg actual_bilipschitz_face_area⟩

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
/-- All geometric conclusions for the actual filled surface from the
three ordinary normal geometry and triangulation inputs. The degree,
cardinality, assigned cusp count, disk incidence count and volume
bounds hold with the same physical metric and the same triangles. -/
theorem filled_geometric_mesh
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) :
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
    actual_filled_bowditch_triangulation hMin hHess hBow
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

end

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.External.HyperbolicPacking
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.SourceCuspFilling
open Set MeasureTheory
open scoped ENNReal
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀

namespace WP.V5.Spectral.PlanarCutoffs

set_option maxHeartbeats 3000000 in
-- Choose the mesh on the canonical sphere before passing to the angular integral.
open _root_.Classical in
/-- Existence of the actual mesh and the full probability comparison
for the assigned centers under the geometric and planar graph inputs.
No triangulation, incidence bound, or assignment is supplied by the caller. -/
theorem joint_cusp_mesh_count
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation)
    (hGGN : WP.V5.CuspOpening.PlanarResistanceCountComparison) :
    ∃ (A L : NNReal) (D : ℝ) (K : ℕ) (c B : ℝ),
      0 < A ∧ 0 < L ∧ 0 < D ∧ 0 < c ∧ 0 < B ∧
      ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n) (p : ∀ X, FilledWPSphere (W₀) hs X),
      ∃ T : ∀ X, ClosedSurfaceTriangulation (jointFilledSphere hs X (p X)) A L D,
      let _ (X : (G₀).Moduli 0 n (fun _ => 0)) : Fintype (T X).Vertex := (T X).vertexFinite
      ∃ atFace : ∀ X, Fin n → (T X).Face,
        (∀ X i, let C := ((W₀).typeData 0 n hs).sourceCusps X
          newPoint C.lift.group (sourceCuspEquiv C (C.labels i)) ∈
          range (realizedTriangleFace (T X).vertices (T X).homeomorph (atFace X i))) ∧
        ∀ u : ℝ, 1 ≤ u →
        let bad := fun X => resistanceFailureVertices (triangleOneSkeleton (T X).vertices) c u
        let rate := ENNReal.ofReal (c⁻¹ * resistanceFailureRate u)
        let cost := (n : ℝ≥0∞)⁻¹ * (((K : ℝ≥0∞) * rate) *
          ∫⁻ X, (Fintype.card (T X).Vertex : ℝ≥0∞) ∂wpProbability (G₀) 0 n)
        meanBadLabelFraction (wpProbability (G₀) 0 n) n
          (fun X i => (T X).vertices (atFace X i) 0 ∈ bad X) ≤ cost ∧
        cost ≤ ENNReal.ofReal (3 / ((A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)) *
          B * (K * c⁻¹) * resistanceFailureRate u) := by
  obtain ⟨A, L, D, _, _, _, hA, hL, hD, _, hmesh⟩ := filled_geometric_mesh hMin hHess hBow
  obtain ⟨K, c, B, hc, hB, hcount⟩ := joint_cusp_root_count hGGN A L hA hL
  refine ⟨A, L, D, K, c, B, hA, hL, hD, hc, hB, ?_⟩
  intro n hn hs p
  let T (X) : ClosedSurfaceTriangulation (jointFilledSphere hs X (p X)) A L D :=
    (hmesh _ n (((W₀).typeData 0 n hs).sourceCusps X) (p X)).choose
  exact ⟨T, hcount n hn hs p D T⟩

end WP.V5.Spectral.PlanarCutoffs
