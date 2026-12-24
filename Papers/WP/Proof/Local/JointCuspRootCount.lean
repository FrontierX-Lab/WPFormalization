import Papers.WP.Proof.Geometry.ActualCuspCutoff.BadCuspMean
import Papers.WP.Proof.Geometry.ActualCuspCutoff.BowditchFilledTriangulation
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.ChartDistance
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.NPSTarget
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Papers.WP.Proof.Geometry.ActualModifiedArea.RootMean
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN6FixedLabelFailure
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualMeasuredPhysicalCuspRelabel
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPDictionary
import Vendor.Luzin.AnalyticNullMeasurable
import Papers.WP.Proof.Local.ActualClosedPlanarCapping

/-! Appendix N.3, step 2. Charge the actual vertices of an admissible
triangulation to the areas of disjoint open faces. Integrate this pointwise
inequality before taking the uniform cusp root. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.MeasuredGeometry

variable {A L : NNReal} {D : ℝ}

/-- The interiors are subsets of the original metric space, with its given area. -/
def ClosedSurfaceTriangulation.faceMass {S : ProperPointedMeasured}
    (T : ClosedSurfaceTriangulation S A L D) (i : T.Face) : ℝ≥0∞ :=
  S.measure (realizedTriangleFace T.vertices T.homeomorph i '' referenceTriangleInterior)

/-- Step 1 gives a uniform lower bound on the areas of the open faces.
This charges each vertex of the actual one-skeleton at most once. -/
theorem ClosedSurfaceTriangulation.vertex_area_charge {S : ProperPointedMeasured}
    (T : ClosedSurfaceTriangulation S A L D) {a : ℝ}
    (ha : 0 < a) (hface : ∀ i, ENNReal.ofReal a ≤ T.faceMass i) :
    letI := T.vertexFinite
    (Fintype.card T.Vertex : ℝ≥0∞) ≤ ENNReal.ofReal (3 / a) * S.measure univ := by
  classical
  let _ := T.faceFinite
  let _ := T.vertexFinite
  refine vertex_card_le_triangle_area S.measure
    (fun i => realizedTriangleFace T.vertices T.homeomorph i '' referenceTriangleInterior)
    (fun i => Finset.univ.image (T.vertices i)) a ha ?_ ?_ hface ?_ ?_
  · intro i
    exact (realized_triangle_interior_open T.vertices T.homeomorph
      T.vertexDistinct T.faceDistinct i).measurableSet
  · exact realized_triangle_interiors_disjoint T.vertices T.homeomorph
      T.vertexDistinct T.faceDistinct
  · intro v
    obtain ⟨i, j, hj⟩ := T.vertexCover v
    exact ⟨i, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩⟩
  · intro i
    exact Finset.card_image_le.trans (by simp)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → ProperPointedMeasured) (T : ∀ X, ClosedSurfaceTriangulation (S X) A L D)

/-- An arbitrary pointwise choice of admissible triangulations suffices for the
upper bound. No invariance or independence of the chosen triangulation is used. -/
theorem mean_vertex_cost {n : ℕ} (hn : n ≠ 0) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hface : ∀ X i, ENNReal.ofReal a ≤ (T X).faceMass i)
    (harea : (∫⁻ X, (S X).measure univ ∂μ) ≤ ENNReal.ofReal (B * n))
    (r : ℝ) (_hr : 0 ≤ r) :
    let _ (X : Ω) : Fintype (T X).Vertex := (T X).vertexFinite
    (n : ℝ≥0∞)⁻¹ * (ENNReal.ofReal r * ∫⁻ X, (Fintype.card (T X).Vertex : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (3 / a * B * r) := by
  let _ (X : Ω) : Fintype (T X).Vertex := (T X).vertexFinite
  have hv : (∫⁻ X, (Fintype.card (T X).Vertex : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (3 / a) * ENNReal.ofReal (B * n) := by
    calc
      _ ≤ ∫⁻ X, ENNReal.ofReal (3 / a) * (S X).measure univ ∂μ :=
        lintegral_mono fun X => (T X).vertex_area_charge ha (hface X)
      _ = ENNReal.ofReal (3 / a) * ∫⁻ X, (S X).measure univ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl harea
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hv)).trans_eq ?_
  have hnorm : (n : ℝ≥0∞)⁻¹ * n = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)
  rw [ENNReal.ofReal_mul hB.le, ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (show 0 ≤ 3 / a * B by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 3 / a by positivity)]
  calc
    _ = ((n : ℝ≥0∞)⁻¹ * n) *
        (ENNReal.ofReal (3 / a) * ENNReal.ofReal B * ENNReal.ofReal r) := by ac_rfl
    _ = _ := by rw [hnorm, one_mul]

open _root_.Classical in
/-- The probability bound before and after cancelling the area budget. The
left event is exactly the one-skeleton resistance failure at the assigned
vertex. This comparison can be applied pointwise to a graph count estimate. -/
theorem mean_assigned_vertex_failure {n K : ℕ} (hn : n ≠ 0) {a B c u : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hc : 0 < c) (hu : 1 ≤ u)
    (hface : ∀ X i, ENNReal.ofReal a ≤ (T X).faceMass i)
    (harea : (∫⁻ X, (S X).measure univ ∂μ) ≤ ENNReal.ofReal (B * n))
    (assign : ∀ X, Fin n → (T X).Vertex)
    (hmult : ∀ X v, (Finset.univ.filter (fun j => assign X j = v)).card ≤ K) :
    let _ (X : Ω) : Fintype (T X).Vertex := (T X).vertexFinite
    let bad := fun X => resistanceFailureVertices (triangleOneSkeleton (T X).vertices) c u
    let rate := ENNReal.ofReal (c⁻¹ * resistanceFailureRate u)
    let cost := (n : ℝ≥0∞)⁻¹ * (((K : ℝ≥0∞) * rate) *
      ∫⁻ X, (Fintype.card (T X).Vertex : ℝ≥0∞) ∂μ)
    (∀ X, ((bad X).card : ℝ≥0∞) ≤ rate * (Fintype.card (T X).Vertex : ℝ≥0∞)) →
      meanBadLabelFraction μ n (fun X j => assign X j ∈ bad X) ≤ cost ∧
      cost ≤ ENNReal.ofReal (3 / a * B * (K * c⁻¹) * resistanceFailureRate u) := by
  let _ (X : Ω) : Fintype (T X).Vertex := (T X).vertexFinite
  intro _inst bad rate cost hcount
  constructor
  · exact mean_bad_labels_le_expected_vertex_count μ n K rate ENNReal.ofReal_ne_top
      (fun X => (T X).Vertex) bad assign _ hcount hmult (fun _ _ h => h)
  · have hr : 0 ≤ resistanceFailureRate u :=
      mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hu) _) (Real.log_nonneg hu)
    have h := mean_vertex_cost μ S T hn ha hB hface harea
      (K * (c⁻¹ * resistanceFailureRate u)) (by positivity)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast] at h
    exact h.trans_eq (congrArg ENNReal.ofReal (by ring))

end WP.V5.Spectral.PlanarCutoffs

end

/-! The metric and area of a realized conformal surface use the same
weight. Compare them on small coordinate balls and sum over the actual
first-chart cells. No normalization of Hausdorff measure is presumed. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter Function
open scoped ENNReal Topology Manifold ContDiff

namespace WP.V5.Geometry.ConformalNormal
open WP.V5.MeasuredGeometry MetricConstruction

private def planeScale : ℝ≥0∞ := by
  let _ : (μH[2] : Measure ℂ).IsAddHaarMeasure := by
    simpa using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := ℂ)
  exact ENNReal.ofNNReal (Measure.addHaarScalarFactor (volume : Measure ℂ) μH[2])

/-- Two-dimensional Hausdorff area with the normalization from the complex plane. -/
def planeArea {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (s : Set X) :
    ℝ≥0∞ := planeScale * μH[2] s

theorem planeArea_complex (s : Set ℂ) : planeArea s = volume s := by
  let _ : (μH[2] : Measure ℂ).IsAddHaarMeasure := by
    simpa using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := ℂ)
  have h := Measure.isAddLeftInvariant_eq_smul (volume : Measure ℂ) μH[2]
  have h' := congrArg (fun m : Measure ℂ => m s) h.symm
  simpa only [planeArea, planeScale, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] using h'

/-- Compare two images of the same parameter set, in possibly different spaces. -/
theorem planeArea_image_le {α X Y : Type}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set α} {f : α → X} {g : α → Y} (hf : InjOn f s)
    {k : ℝ} (hk : 0 ≤ k)
    (hlip : ∀ p ∈ s, ∀ q ∈ s, dist (g p) (g q) ≤ k * dist (f p) (f q)) :
    planeArea (g '' s) ≤ ENNReal.ofReal (k ^ 2) * planeArea (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [planeArea]
  let _ : Nonempty α := ⟨hs.choose⟩
  let F := g ∘ Function.invFunOn f s
  have hF (x : α) (hx : x ∈ s) : F (f x) = g x :=
    congrArg g (hf.leftInvOn_invFunOn hx)
  have hfl : LipschitzOnWith ⟨k, hk⟩ F (f '' s) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hF x hx, hF y hy]
    exact hlip x hx y hy
  have he : F '' (f '' s) = g '' s := by
    rw [image_image]
    exact image_congr (fun x hx => hF x hx)
  have h := hfl.hausdorffMeasure_image_le (d := (2 : ℕ)) (by norm_num)
  rw [he, ENNReal.rpow_natCast] at h
  have hb : μH[2] (g '' s) ≤ ENNReal.ofReal (k ^ 2) * μH[2] (f '' s) := by
    rw [ENNReal.ofReal_pow hk]
    rw [show ENNReal.ofReal k = ENNReal.ofNNReal ⟨k, hk⟩ from
      ENNReal.ofReal_coe_nnreal (p := ⟨k, hk⟩)]
    simpa only [Nat.cast_ofNat] using h
  unfold planeArea
  exact (mul_le_mul' (le_refl planeScale) hb).trans_eq (mul_left_comm _ _ _)

private theorem planeArea_iUnion {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : ℕ → Set X) (hd : Pairwise (Disjoint on s)) (hm : ∀ n, MeasurableSet (s n)) :
    planeArea (⋃ n, s n) = ∑' n, planeArea (s n) := by
  unfold planeArea
  rw [measure_iUnion hd hm, ENNReal.tsum_mul_left]

variable {X : ProperPointedMeasured} (g : ConformalRealization X)
local notation "e" => g.atlas.chart

include g
private theorem chart_metric_window (i : ℕ) (t : ℝ) (ht : t < 1)
    (z : ℂ) (hz : letI := g.charts; z ∈ (e i).target) :
    letI := g.charts
    ∃ (U : Set ℂ) (m b : ℝ), z ∈ U ∧ IsOpen U ∧ 0 < m ∧ 0 < b ∧ t * b ≤ m ∧
      (∀ p ∈ U, m ≤ g.weight.weight i p ∧ g.weight.weight i p ≤ b) ∧
      ∀ p ∈ U, ∀ q ∈ U,
        Real.sqrt m * dist p q ≤ dist ((e i).symm p) ((e i).symm q) ∧
        dist ((e i).symm p) ((e i).symm q) ≤ Real.sqrt b * dist p q := by
  let _ := g.charts
  let _ := g.analytic
  let a := g.weight.weight i z
  have ha : 0 < a := g.weight.positive i z hz
  let b := a + (1 - t) * a / 2
  let m := max (a / 2) (t * b)
  have hab : a < b := lt_add_of_pos_right _ (half_pos (mul_pos (sub_pos.mpr ht) ha))
  have hm : 0 < m := lt_of_lt_of_le (half_pos ha) (le_max_left _ _)
  have hma : m < a := by
    refine max_lt (half_lt_self ha) ?_
    unfold b
    nlinarith [mul_pos (sub_pos.mpr ht) ha, mul_nonneg (sq_nonneg (1 - t)) ha.le]
  have hcont := (g.weight.continuous i).continuousAt ((e i).open_target.mem_nhds hz)
  have hnh : (e i).target ∩ g.weight.weight i ⁻¹' Ioo m b ∈ 𝓝 z :=
    inter_mem ((e i).open_target.mem_nhds hz) (hcont (Ioo_mem_nhds hma hab))
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnh
  refine ⟨ball z (r / 3), m, b, mem_ball_self (by positivity), isOpen_ball, hm,
    ha.trans hab, le_max_right _ _, ?_, ?_⟩
  · intro p hp
    have h := (hball (show p ∈ closedBall z r from mem_closedBall.mpr
      (by linarith [mem_ball.mp hp]))).2
    exact ⟨h.1.le, h.2.le⟩
  intro p hp q hq
  have hpz := mem_ball.mp hp
  have hqz := mem_ball.mp hq
  have hpT := (hball (mem_closedBall.mpr (show dist p z ≤ r by linarith))).1
  have hqT := (hball (mem_closedBall.mpr (show dist q z ≤ r by linarith))).1
  have hsub : closedBall p (dist p q) ⊆ closedBall z r := by
    intro u hu
    apply mem_closedBall.mpr
    linarith [mem_closedBall.mp hu, dist_triangle u p z, dist_triangle_right p q z]
  have hinside : closedBall ((e i) ((e i).symm p)) (dist p q) ⊆ (e i).target := by
    rw [(e i).right_inv hpT]
    exact (hsub.trans hball).trans inter_subset_left
  have hw (u : ℂ) (hu : u ∈ closedBall ((e i) ((e i).symm p)) (dist p q)) :
      m ≤ g.weight.weight i u ∧ g.weight.weight i u ≤ b := by
    rw [(e i).right_inv hpT] at hu
    exact ⟨(hball (hsub hu)).2.1.le, (hball (hsub hu)).2.2.le⟩
  constructor
  · rcases eq_or_ne p q with rfl | hpq
    · simp
    have h := original_intrinsicEDist_lower_outside_chart g.weight i
      ((e i).map_target hpT) (q := (e i).symm q) (dist_pos.mpr hpq) hm.le hinside
      (fun u hu => (hw u hu).1) (by
        rintro ⟨u, hu, heq⟩
        have huT := hinside (ball_subset_closedBall hu)
        have he : u = q := (e i).symm.injOn huT hqT heq
        rw [he, (e i).right_inv hpT] at hu
        exact (lt_irrefl _) (by simpa only [mem_ball, dist_comm q p] using hu))
    rw [← g.metric_eq] at h
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h
  · have h := original_intrinsicEDist_le_chart_dist g.weight i
      ((e i).map_target hpT) ((e i).map_target hqT) dist_nonneg (ha.trans hab).le hinside
      (fun u hu => (hw u hu).2) (by rw [(e i).right_inv hqT, (e i).right_inv hpT, dist_comm])
    rw [← g.metric_eq, (e i).right_inv hpT, (e i).right_inv hqT] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private theorem chart_area_window (i : ℕ) (t : ℝ≥0∞) (ht : t < 1)
    (z : ℂ) (hz : letI := g.charts; z ∈ (e i).target) :
    letI := g.charts
    ∃ U : Set ℂ, z ∈ U ∧ IsOpen U ∧ ∀ s : Set ℂ, MeasurableSet s →
      s ⊆ (e i).target → s ⊆ U →
      t * coordinateArea g.weight i s ≤ planeArea ((e i).symm '' s) ∧
      t * planeArea ((e i).symm '' s) ≤ coordinateArea g.weight i s := by
  let _ := g.charts
  have ht' : t.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal
      (ne_top_of_lt ht) ENNReal.one_ne_top).mpr ht
  obtain ⟨U, m, b, hzU, hU, hm, hb, hmb, hw, hd⟩ := chart_metric_window g i t.toReal ht' z hz
  refine ⟨U, hzU, hU, ?_⟩
  intro s hs hst hsu
  have hm' := ENNReal.ofReal_le_ofReal hmb
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ne_top_of_lt ht)] at hm'
  have hub : planeArea ((e i).symm '' s) ≤ ENNReal.ofReal b * volume s := by
    have h := planeArea_image_le (f := id) (g := (e i).symm) (s := s)
      (injective_id.injOn) (Real.sqrt_nonneg b)
      (fun p hp q hq => (hd p (hsu hp) q (hsu hq)).2)
    rwa [image_id, planeArea_complex, Real.sq_sqrt hb.le] at h
  have hlb : ENNReal.ofReal m * volume s ≤ planeArea ((e i).symm '' s) := by
    have h := planeArea_image_le (g := id) ((e i).symm.injOn.mono hst)
      (inv_nonneg.mpr (Real.sqrt_nonneg m))
      (fun p hp q hq => (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hm)).mpr
        (hd p (hsu hp) q (hsu hq)).1)
    rw [image_id, planeArea_complex, inv_pow, Real.sq_sqrt hm.le,
      ENNReal.ofReal_inv_of_pos hm] at h
    exact (mul_le_mul' le_rfl h).trans_eq (by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hm).ne'
        ENNReal.ofReal_ne_top, one_mul])
  have hcoord : ENNReal.ofReal m * volume s ≤ coordinateArea g.weight i s ∧
      coordinateArea g.weight i s ≤ ENNReal.ofReal b * volume s := by
    rw [coordinateArea, withDensity_apply _ hs]
    constructor
    · simpa only [setLIntegral_const] using
        (setLIntegral_mono' (μ := volume) (f := fun _ => ENNReal.ofReal m)
          (g := fun z => ENNReal.ofReal (g.weight.weight i z)) hs
          (fun p hp => ENNReal.ofReal_le_ofReal (hw p (hsu hp)).1))
    · simpa only [setLIntegral_const] using
        (setLIntegral_mono' (μ := volume) (f := fun z => ENNReal.ofReal (g.weight.weight i z))
          (g := fun _ => ENNReal.ofReal b) hs
          (fun p hp => ENNReal.ofReal_le_ofReal (hw p (hsu hp)).2))
  have hmul : t * (ENNReal.ofReal b * volume s) ≤ ENNReal.ofReal m * volume s := by
    rw [← mul_assoc]
    exact mul_le_mul' hm' le_rfl
  exact ⟨(mul_le_mul' le_rfl hcoord.2).trans (hmul.trans hlb),
    (mul_le_mul' le_rfl hub).trans (hmul.trans hcoord.1)⟩

private theorem chart_area_exact (i : ℕ) (s : Set ℂ) (hs : MeasurableSet s)
    (hst : letI := g.charts; s ⊆ (e i).target) :
    letI := g.charts
    coordinateArea g.weight i s = planeArea ((e i).symm '' s) := by
  let _ := g.charts
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [planeArea]
  let _ : Nonempty s := hne.to_subtype
  suffices h : ∀ t : ℝ≥0∞, t < 1 →
      t * coordinateArea g.weight i s ≤ planeArea ((e i).symm '' s) ∧
      t * planeArea ((e i).symm '' s) ≤ coordinateArea g.weight i s from
    le_antisymm (ENNReal.le_of_forall_lt_one_mul_le (fun t ht => (h t ht).1))
      (ENNReal.le_of_forall_lt_one_mul_le (fun t ht => (h t ht).2))
  intro t ht
  choose U hz hU he using fun z : s => chart_area_window g i t ht z.1 (hst z.2)
  obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover U hU
    (fun z hz' => mem_iUnion.mpr ⟨⟨z, hz'⟩, hz _⟩)
  let V (n : ℕ) := s ∩ U (f n)
  let D := disjointed V
  have hD : ∀ n, MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun n => hs.inter (hU (f n)).measurableSet)
  have htD (n : ℕ) : D n ⊆ (e i).target :=
    (disjointed_subset V n).trans (inter_subset_left.trans hst)
  have hcover : ⋃ n, D n = s := by
    rw [show D = disjointed V from rfl, iUnion_disjointed]
    simp only [V, ← inter_iUnion, inter_eq_left.mpr hf]
  have hdD : Pairwise (Disjoint on D) := disjoint_disjointed V
  have hsource : coordinateArea g.weight i s = ∑' n, coordinateArea g.weight i (D n) := by
    rw [← measure_iUnion hdD hD, hcover]
  have himage : planeArea ((e i).symm '' s) = ∑' n, planeArea ((e i).symm '' D n) := by
    let B (n : ℕ) := (e i).symm '' D n
    have hm (n : ℕ) : MeasurableSet (B n) :=
      (hD n).image_of_continuousOn_injOn ((e i).continuousOn_symm.mono (htD n))
        ((e i).symm.injOn.mono (htD n))
    have hd : Pairwise (Disjoint on B) := by
      intro j k hjk
      apply disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have heq := (e i).symm.injOn (htD k hy) (htD j hx) hxy
      exact disjoint_left.mp (hdD hjk) hx (heq ▸ hy)
    rw [← planeArea_iUnion B hd hm]
    simp only [B, ← image_iUnion, hcover]
  have heD (n : ℕ) := he (f n) (D n) (hD n) (htD n)
    ((disjointed_subset V n).trans inter_subset_right)
  rw [hsource, himage, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨ENNReal.tsum_le_tsum (fun n => (heD n).1), ENNReal.tsum_le_tsum (fun n => (heD n).2)⟩

/-- The area in the realization is the same measure as normalized Hausdorff area. -/
theorem ConformalRealization.measure_eq_planeArea (s : Set X) : X.measure s = planeArea s := by
  let _ := g.charts
  suffices h : X.measure = planeScale • μH[2] by
    rw [h, Measure.smul_apply]
    rfl
  ext S hS
  rw [g.area_eq, areaMeasure_apply g.weight S hS, Measure.smul_apply]
  let D (n : ℕ) := S ∩ chartCell g.atlas n
  have hm (n : ℕ) : MeasurableSet (D n) := hS.inter (chartCell_measurable _ _)
  have hd : Pairwise (Disjoint on D) := fun _ _ h => (chartCell_pairwiseDisjoint _ h).mono
    inter_subset_right inter_subset_right
  have hcov : ⋃ n, D n = S := by
    ext p
    exact ⟨fun hp => (mem_iUnion.mp hp).choose_spec.1,
      fun hp => mem_iUnion.mpr ⟨_, hp, point_mem_first_cell g.atlas p⟩⟩
  change _ = planeArea S
  have hsum : planeArea S = ∑' n, planeArea (D n) := hcov ▸ planeArea_iUnion D hd hm
  rw [hsum]
  refine tsum_congr (fun i => ?_)
  let R := (e i).symm ⁻¹' S ∩ coordinateCell g.atlas i
  have hR : R = (e i) '' D i := by
    ext z
    constructor
    · rintro ⟨hz, hcell⟩
      have hzT := coordinateCell_subset _ _ hcell
      have hp := (e i).map_target hzT
      exact ⟨_, ⟨hz, (coordinateCell_at g.atlas i _ hp).mp (by
        rwa [(e i).right_inv hzT])⟩, (e i).right_inv hzT⟩
    · rintro ⟨p, ⟨hp, hc⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, (e i).left_inv hc.1] using hp,
        (coordinateCell_at g.atlas i p hc.1).mpr hc⟩
  have hsubset : D i ⊆ (e i).source := fun _ hp => hp.2.1
  have hRm : MeasurableSet R := by
    rw [hR]
    exact (hm i).image_of_continuousOn_injOn ((e i).continuousOn.mono hsubset)
      ((e i).injOn.mono hsubset)
  have hRi : (e i).symm '' R = D i := by
    rw [hR]
    exact (e i).leftInvOn.image_image' hsubset
  rw [Measure.restrict_apply' (coordinateCell_measurable _ _)]
  exact (chart_area_exact g i R hRm (inter_subset_right.trans (coordinateCell_subset _ _))).trans
    (congrArg planeArea hRi)

end WP.V5.Geometry.ConformalNormal

end

/-! The area inequality for the original equilateral reference triangle,
with sharp inverse and forward constants in the Euclidean metric. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

/-- The exact comparison for the original surface area and reference triangle. -/
theorem actual_bilipschitz_face_area : BiLipschitzFaceAreaComparison := by
  intro X g f A L hA hL hi hf S _
  let z (p : referenceTriangle) := Complex.equivRealProdCLM.symm p.val
  have hz : Function.Injective z :=
    Complex.equivRealProdCLM.symm.injective.comp Subtype.val_injective
  have hdist (p q : referenceTriangle) :
      dist (z p) (z q) = ‖Complex.equivRealProdCLM.symm (p.val - q.val)‖ := by
    rw [dist_eq_norm, map_sub]
  have hinv (p q : referenceTriangle) : dist (z p) (z q) ≤ A * dist (f p) (f q) := by
    rw [hdist]
    exact hi p q
  have hforward (p q : referenceTriangle) : dist (f p) (f q) ≤ L * dist (z p) (z q) := by
    rw [hdist]
    exact hf p q
  have hfi : Function.Injective f := by
    intro p q hpq
    apply hz
    exact dist_eq_zero.mp (le_antisymm
      (by simpa only [hpq, dist_self, mul_zero] using hinv p q) dist_nonneg)
  have hinv' := planeArea_image_le (g := z) (s := S) hfi.injOn
    (show 0 ≤ (A : ℝ) by positivity) (fun p _ q _ => hinv p q)
  have hforward' := planeArea_image_le (g := f) (s := S) hz.injOn
    (show 0 ≤ (L : ℝ) by positivity) (fun p _ q _ => hforward p q)
  have hvol : planeArea (z '' S) = (volume : Measure (ℝ × ℝ)) (Subtype.val '' S) := by
    have he : z '' S = Complex.measurableEquivRealProd ⁻¹' (Subtype.val '' S) := by
      ext u
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, (Complex.measurableEquivRealProd.apply_symm_apply p.val).symm⟩
      · rintro ⟨p, hp, he⟩
        refine ⟨p, hp, ?_⟩
        exact Complex.measurableEquivRealProd.injective
          ((Complex.measurableEquivRealProd.apply_symm_apply p.val).trans he)
    rw [planeArea_complex, he]
    exact Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding _
  rw [g.toConformalRealization.measure_eq_planeArea, ← hvol]
  refine ⟨?_, hforward'⟩
  have ha : 0 < (A : ℝ) ^ 2 := by positivity
  rw [inv_pow, ENNReal.ofReal_inv_of_pos ha]
  exact (mul_le_mul' le_rfl hinv').trans_eq (by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne'
      ENNReal.ofReal_ne_top, one_mul])

/-- The area lower bound required by the vertex calculation is intrinsic to
the triangulation with its prescribed bilipschitz constants. -/
theorem ClosedSurfaceTriangulation.faceMass_lower {X : ProperPointedMeasured}
    (g : SmoothRealization X) {A L : NNReal} {D : ℝ}
    (T : ClosedSurfaceTriangulation X A L D) (hA : 0 < A) (hL : 0 < L) (i : T.Face) :
    ENNReal.ofReal ((A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)) ≤ T.faceMass i := by
  have h := (actual_bilipschitz_face_area X g
    (realizedTriangleFace T.vertices T.homeomorph i) A L hA hL
    (T.inverseDist i) (T.forwardDist i) referenceTriangleInterior
    reference_triangle_interior_open.measurableSet).1
  rw [reference_triangle_interior_area, ← ENNReal.ofReal_mul (by positivity)] at h
  exact h

end WP.V5.Spectral.PlanarCutoffs

end

/-! Display (N.6) on the actual WP family. The admissibility parameters
in the finite-graph estimate are fixed before the surface and the scale. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.External.HyperbolicPacking
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open Set MeasureTheory
open scoped ENNReal
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.Spectral.PlanarCutoffs

set_option maxHeartbeats 3000000 in
-- The canonical WP source reduces through the common cohomological realization.
/-- The original regularized sphere. Its area measure is the one used in (N.4). -/
def jointFilledSphere {n : ℕ} (hs : WP.Stable 0 n)
    (X : (G₀).Moduli 0 n (fun _ => 0)) (p : FilledWPSphere (W₀) hs X) :
    ProperPointedMeasured := sourcePointed (((W₀).typeData 0 n hs).sourceCusps X) p

set_option maxHeartbeats 3000000 in
-- The joint WP family and filled metric are unfolded together.
/-- The displayed inequality (N.6) for every admissible triangulation.
The constant is uniform over all numbers of cusps and choices of roots,
and no bound on the expected vertex count is supplied as an argument. -/
theorem joint_cusp_vertex_rate (A : NNReal) (C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n)
      (p : ∀ X, FilledWPSphere (W₀) hs X) (L : NNReal) (D : ℝ)
      (T : ∀ X, ClosedSurfaceTriangulation (jointFilledSphere hs X (p X)) A L D),
      let _ (X : (G₀).Moduli 0 n (fun _ => 0)) : Fintype (T X).Vertex := (T X).vertexFinite
      0 < L →
      ∀ u : ℝ, 1 ≤ u →
        (n : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (C * resistanceFailureRate u) *
          ∫⁻ X, (Fintype.card (T X).Vertex : ℝ≥0∞) ∂wpProbability (G₀) 0 n) ≤
            ENNReal.ofReal (C' * resistanceFailureRate u) := by
  let a := (A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨B, hB, harea⟩ := wpModifiedArea_sphere_lintegral_bound W₀ T₀ μ₀
    J₀
  refine ⟨3 / a * B * C, by positivity, ?_⟩
  intro n hn hs p L D T _inst hL u hu
  have hface (X) (i : (T X).Face) : ENNReal.ofReal a ≤ (T X).faceMass i :=
    (T X).faceMass_lower (sourceGeometry (((W₀).typeData 0 n hs).sourceCusps X) (p X))
      hA hL i
  have hr : 0 ≤ resistanceFailureRate u :=
    mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hu) _) (Real.log_nonneg hu)
  rw [mul_assoc (3 / a * B)]
  exact mean_vertex_cost (wpProbability (G₀) 0 n) (fun X => jointFilledSphere hs X (p X)) T
    (show n ≠ 0 by omega) ha hB hface (harea n hn hs) _ (mul_nonneg hC.le hr)

set_option maxHeartbeats 3000000 in
-- The joint WP family and filled metric are unfolded together.
open _root_.Classical in
/-- The uniform-label estimate includes the original finite-graph failure
test. The comparison uses multiplicity rather than identifying the two
root laws. In the second inequality the same triangle family is retained. -/
theorem joint_cusp_failure_comparison (K : ℕ) (A : NNReal) (c : ℝ)
    (hA : 0 < A) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n)
      (p : ∀ X, FilledWPSphere (W₀) hs X) (L : NNReal) (D : ℝ)
      (T : ∀ X, ClosedSurfaceTriangulation (jointFilledSphere hs X (p X)) A L D)
      (assign : ∀ X, Fin n → (T X).Vertex),
      let _ (X : (G₀).Moduli 0 n (fun _ => 0)) : Fintype (T X).Vertex := (T X).vertexFinite
      0 < L →
      (∀ X v, (Finset.univ.filter (fun j => assign X j = v)).card ≤ K) →
      ∀ u : ℝ, 1 ≤ u →
      let bad := fun X => resistanceFailureVertices (triangleOneSkeleton (T X).vertices) c u
      let rate := ENNReal.ofReal (c⁻¹ * resistanceFailureRate u)
      let cost := (n : ℝ≥0∞)⁻¹ * (((K : ℝ≥0∞) * rate) *
        ∫⁻ X, (Fintype.card (T X).Vertex : ℝ≥0∞) ∂wpProbability (G₀) 0 n)
      (∀ X, ((bad X).card : ℝ≥0∞) ≤ rate * (Fintype.card (T X).Vertex : ℝ≥0∞)) →
        meanBadLabelFraction (wpProbability (G₀) 0 n) n (fun X j => assign X j ∈ bad X) ≤ cost ∧
        cost ≤ ENNReal.ofReal (3 / ((A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)) *
          B * (K * c⁻¹) * resistanceFailureRate u) := by
  let a := (A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨B, hB, harea⟩ := wpModifiedArea_sphere_lintegral_bound W₀ T₀ μ₀
    J₀
  refine ⟨B, hB, ?_⟩
  intro n hn hs p L D T assign _inst hL hmult u hu
  have hface (X) (i : (T X).Face) : ENNReal.ofReal a ≤ (T X).faceMass i :=
    (T X).faceMass_lower (sourceGeometry (((W₀).typeData 0 n hs).sourceCusps X) (p X))
      hA hL i
  exact mean_assigned_vertex_failure (wpProbability (G₀) 0 n)
    (fun X => jointFilledSphere hs X (p X)) T (show n ≠ 0 by omega)
    ha hB hc hu hface (harea n hn hs) assign hmult

set_option maxHeartbeats 3000000 in
-- The degree bound refers to the graph on the actual compactification.
open _root_.Classical in
/-- For every admissible bounded-degree triangulation, only the uniform
finite planar resistance theorem is needed for the assigned cusp count.
In particular neither the graph-count bound on the WP family nor a
measurable or equivariant choice of triangulations is an argument. -/
theorem joint_cusp_count_of_planar_resistance
    (hGGN : WP.V5.CuspOpening.PlanarResistanceCountComparison) (d K : ℕ)
    (A : NNReal) (hA : 0 < A) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n)
      (p : ∀ X, FilledWPSphere (W₀) hs X) (L : NNReal) (D : ℝ)
      (T : ∀ X, ClosedSurfaceTriangulation (jointFilledSphere hs X (p X)) A L D)
      (assign : ∀ X, Fin n → (T X).Vertex),
      let _ (X : (G₀).Moduli 0 n (fun _ => 0)) : Fintype (T X).Vertex := (T X).vertexFinite
      0 < L →
      (∀ X v, (triangleOneSkeleton (T X).vertices).degree v ≤ d) →
      (∀ X v, (Finset.univ.filter (fun j => assign X j = v)).card ≤ K) →
      ∀ u : ℝ, 1 ≤ u →
      let bad := fun X => resistanceFailureVertices (triangleOneSkeleton (T X).vertices) c u
      let rate := ENNReal.ofReal (c⁻¹ * resistanceFailureRate u)
      let cost := (n : ℝ≥0∞)⁻¹ * (((K : ℝ≥0∞) * rate) *
        ∫⁻ X, (Fintype.card (T X).Vertex : ℝ≥0∞) ∂wpProbability (G₀) 0 n)
      meanBadLabelFraction (wpProbability (G₀) 0 n) n (fun X j => assign X j ∈ bad X) ≤ cost ∧
        cost ≤ ENNReal.ofReal (3 / ((A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)) *
          B * (K * c⁻¹) * resistanceFailureRate u) := by
  obtain ⟨c, hc, hgraph⟩ := hGGN d
  obtain ⟨B, hB, hbound⟩ := joint_cusp_failure_comparison K A c hA hc
  refine ⟨c, B, hc, hB, ?_⟩
  intro n hn hs p L D T assign _inst hL hdeg hmult u hu
  apply hbound n hn hs p L D T assign hL hmult u hu
  intro X
  have hS : Nonempty (jointFilledSphere hs X (p X) ≃ₜ WP.Topology.StandardOrientable.model 0 0) :=
    wp_filled_sphere WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping W₀ n hs X
  exact hgraph (T X).Vertex (triangleOneSkeleton (T X).vertices)
    (WP.V5.CuspOpening.spherical_triangulation_planar _ A L D (T X) hS) (hdeg X) u hu

end WP.V5.Spectral.PlanarCutoffs

end

/-! Appendix N.3, step 2. The intrinsic cutoff event is defined before
choosing a triangulation. Its completed probability is identical at every
physical cusp, even when the triangulation does not respect permutations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.FiniteForestGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspAngularNorm

open private original_wp_fixed_cutoff_failure_meas_and_exchange
  from Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN6FixedLabelFailure

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc}
    (W : ClassicalWPSource SB) (slices : ClassicalBorderedSlices W)

set_option maxHeartbeats 2400000 in
-- The angular tree chart and physical source must agree on each label.
include slices in
/-- The actual WP dictionary and native measured cusp permutations give
the fixed-label event an equal-mass Borel hull at all three cutoff budgets. -/
theorem wp_cusp_failure_eq_uniform (N : ℕ) (hs : WP.Stable 0 (N + 2))
    (j : Fin (N + 2)) (M : NNReal) (a E : ℝ≥0∞) :
    let μ := wpProbability G 0 (N + 2)
    let bad : G.Moduli 0 (N + 2) (fun _ => 0) → Fin (N + 2) → Prop := fun X i =>
      let C := (W.typeData 0 (N + 2) hs).sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels i)) M a E
    NullMeasurableSet {X | bad X j} μ ∧
    μ {X | bad X j} = meanBadLabelFraction μ (N + 2) bad ∧
    ∃ B, MeasurableSet B ∧ {X | bad X j} ⊆ B ∧ μ B = μ {X | bad X j} := by
  intro μ bad
  let D := actualFiniteWPDictionary (W.typeData 0 (N + 2) hs)
  let _ : IsFiniteMeasure (fixedSizeTreeMeasure 0 N) := old_wp_angular_law_finite D
  obtain ⟨hm, he⟩ := original_wp_fixed_cutoff_failure_meas_and_exchange W
    actualFiniteWPNormalizedGeometrySource N hs D
    (fun _ h => MeasureTheory.AnalyticSet.nullMeasurableSet h _)
    (classicalWPPhysicalCuspRelabeling_of_native_pants W slices) M a E
  refine ⟨hm j, ?_, toMeasurable μ {X | bad X j}, measurableSet_toMeasurable _ _,
    subset_toMeasurable _ _, measure_toMeasurable _⟩
  rw [mean_bad_labels_eq_mean_event_measures_of_nullMeasurable μ (N + 2) bad hm]
  have heq (i : Fin (N + 2)) : μ {X | bad X i} = μ {X | bad X j} := he i j
  simp_rw [heq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast (show N + 2 ≠ 0 by omega))
    (ENNReal.natCast_ne_top _), one_mul]

end WP.V5.CuspOpening

end

/-! The intrinsic event and exchangeability on the actual labelled WP spheres. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.External.HyperbolicPacking
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose

local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀
namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Spectral.CuspAngularNorm
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

set_option maxHeartbeats 3000000 in
-- The source of the angular code is the same measured family used for the area bound.
/-- The original failure event at any fixed label has exactly the probability of
failure at a uniform label. This includes null-measurability and a Borel hull. -/
theorem joint_cusp_failure_eq_uniform (N : ℕ) (hs : WP.Stable 0 (N + 2))
    (j : Fin (N + 2)) (M : NNReal) (a E : ℝ≥0∞) :
    let μ := wpProbability (G₀) 0 (N + 2)
    let bad : (G₀).Moduli 0 (N + 2) (fun _ => 0) → Fin (N + 2) → Prop := fun X i =>
      let C := ((W₀).typeData 0 (N + 2) hs).sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels i)) M a E
    NullMeasurableSet {X | bad X j} μ ∧
    μ {X | bad X j} = meanBadLabelFraction μ (N + 2) bad ∧
    ∃ B, MeasurableSet B ∧ {X | bad X j} ⊆ B ∧ μ B = μ {X | bad X j} :=
  wp_cusp_failure_eq_uniform W₀ J₀ N hs j M a E

open WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

set_option maxHeartbeats 3000000 in
-- The angular count and the smoothing estimate share a concrete source.
/-- The original fixed-label conclusion from the remaining deterministic
geometry, heat and graph comparisons. No angular coding, exchangeability,
capping, WP measure or null-measurability input is required. -/
theorem joint_cusp_failure_probability_of_comparison
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (Metric.ball x R) ≤
          ENNReal.ofReal (2 * Real.pi / K * (Real.cosh (Real.sqrt K * R) - 1)))
    (hResistance : PlanarResistanceCountComparison) :
    ∃ (M : NNReal) (u₀ E Q C₀ : ℝ), 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₀ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N + 2)) (j : Fin (N + 2)) (u : ℝ), u₀ ≤ u →
    let μ := wpProbability (G₀) 0 (N + 2)
    let bad := {X : (G₀).Moduli 0 (N + 2) (fun _ => 0) |
      let C := ((W₀).typeData 0 (N + 2) hs).sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
        (ENNReal.ofReal (Q * u)) (ENNReal.ofReal (E / Real.log u))}
    NullMeasurableSet bad μ ∧
    ∃ B : Set ((G₀).Moduli 0 (N + 2) (fun _ => 0)), MeasurableSet B ∧ bad ⊆ B ∧
      μ bad = μ B ∧ μ B ≤ ENNReal.ofReal (C₀ * resistanceFailureRate u) := by
  obtain ⟨M, u₀, E, Q, C₀, hu₀, hE, hQ, hC, hRate⟩ :=
    wp_original_n1_bad_label_mean W₀ T₀ μ₀ J₀
      hMin hHess hBow actual_bilipschitz_face_area hHeat hBishop
      WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping hResistance
  refine ⟨M, u₀, E, Q, C₀, hu₀, hE, hQ, hC, ?_⟩
  intro N hN hs j u hu μ bad
  obtain ⟨hm, he, B, hB, hsub, hmass⟩ := joint_cusp_failure_eq_uniform N hs j M
    (ENNReal.ofReal (Q * u)) (ENNReal.ofReal (E / Real.log u))
  exact ⟨hm, B, hB, hsub, hmass.symm,
    (hmass.trans he).le.trans (hRate (N + 2) (by omega) hs u hu)⟩

end WP.V5.CuspOpening

end
