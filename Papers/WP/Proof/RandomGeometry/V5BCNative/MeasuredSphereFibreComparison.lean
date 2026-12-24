import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereContourMetric
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereTrimmedBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Compare the metric, area, and root on a (Y.13) fibre using only
its own two distance functions and a common area–time sample. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory ProbabilityTheory Filter
open scoped unitInterval ENNReal Topology ProbabilityTheory UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian
open WP.V5.MeasuredGeometry

/-- The labelled comparison uses one actual common metric for Hausdorff,
Prokhorov and root distances. The bad-area event is expressed wholly in
the two original metrics, so it can be measured before any fibrewise
choice of a common metric. -/
theorem finite_sphere_contour_ghp_le_of_sample_cost
    (X Y : CompactPointedMeasured) (z : I → X) (p : I → Y) (hp : Function.Surjective p)
    (η δ r τ : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hr : 0 < r) (hτ : 0 ≤ τ)
    (hNet : ∀ x, ∃ t, dist x (z t) ≤ η)
    (hDist : ∀ s t, |dist (z s) (z t) - dist (p s) (p t)| ≤ δ)
    {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (F : A → X) (Q : A → Y) (time : A → I)
    (hF : Measurable F) (hQ : Measurable Q)
    (hX : μ.map F = X.measure) (hY : μ.map Q = Y.measure)
    (hBad : μ {a | τ < dist (F a) (z (time a)) + dist (p (time a)) (Q a)} ≤ ENNReal.ofReal τ)
    (u : I) :
    compactGHPDistance (toCompactGHP X) (toCompactGHP Y) ≤
      (dist X.root (z u) + dist (p u) Y.root) + η + τ + 3 * (δ / 2 + r) := by
  obtain ⟨m,hL,hR,hMatch,_,hHaus⟩ := finite_sphere_contour_common_metric z p hp η δ r hη hδ hr hNet hDist
  let _ : MetricSpace (X ⊕ Y) := m
  have hM : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m := ⟨hL,hR⟩
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := @borel (X ⊕ Y) instTopologicalSpaceSum
  let _ : BorelSpace (X ⊕ Y) :=
    ⟨congrArg (fun u => @borel (X ⊕ Y) u) (compact_compatible_sum_topology X Y m hM).symm⟩
  let f : X → X ⊕ Y := Sum.inl
  let g : Y → X ⊕ Y := Sum.inr
  let κ := δ / 2 + r
  have hκ : 0 < κ := add_pos_of_nonneg_of_pos (div_nonneg hδ (by norm_num)) hr
  have hCross (x : X) (y : Y) (t : I) : dist (f x) (g y) ≤ dist x (z t) + dist (p t) y + κ := by
    calc
      _ ≤ dist (f x) (f (z t)) + dist (f (z t)) (g y) := dist_triangle _ _ _
      _ ≤ dist (f x) (f (z t)) + (dist (f (z t)) (g (p t)) + dist (g (p t)) (g y)) :=
        add_le_add_right (dist_triangle _ _ _) _
      _ = _ := by
        rw [hL.dist_eq,hMatch,hR.dist_eq]
        dsimp [κ]
        ring
  have hP : levyProkhorovDist (X.measure.map f) (Y.measure.map g) ≤ τ + κ := by
    apply ENNReal.toReal_le_of_le_ofReal (add_nonneg hτ hκ.le)
    apply levyProkhorovEDist_le_of_forall
    intro e B he heTop hB
    have hGap : τ + κ < e.toReal := by
      apply (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos he.bot_lt.ne' heTop.ne)).mp
      rwa [ENNReal.ofReal_toReal heTop.ne]
    have hFB : Measurable (f ∘ F) := hL.continuous.measurable.comp hF
    have hQB : Measurable (g ∘ Q) := hR.continuous.measurable.comp hQ
    rw [← hX,← hY,Measure.map_map hL.continuous.measurable hF,
      Measure.map_map hR.continuous.measurable hQ,
      Measure.map_apply hFB hB,Measure.map_apply hQB hB,
      Measure.map_apply hFB isOpen_thickening.measurableSet,
      Measure.map_apply hQB isOpen_thickening.measurableSet]
    let Bad := {a | τ < dist (F a) (z (time a)) + dist (p (time a)) (Q a)}
    have hNear (a : A) (ha : a ∉ Bad) : dist (f (F a)) (g (Q a)) < e.toReal :=
      ((hCross (F a) (Q a) (time a)).trans (add_le_add_left (le_of_not_gt ha) κ)).trans_lt hGap
    have hBadE : μ Bad ≤ e := by
      rw [← ENNReal.ofReal_toReal heTop.ne]
      exact hBad.trans (ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right hκ.le).trans hGap.le))
    constructor
    · refine (measure_mono (t := (g ∘ Q) ⁻¹' thickening e.toReal B ∪ Bad) ?_).trans
        ((measure_union_le _ _).trans (add_le_add_right hBadE _))
      intro a ha
      by_cases h : a ∈ Bad
      · exact Or.inr h
      · exact Or.inl (mem_thickening_iff.mpr ⟨f (F a),ha,by rw [dist_comm]; exact hNear a h⟩)
    · refine (measure_mono (t := (f ∘ F) ⁻¹' thickening e.toReal B ∪ Bad) ?_).trans
        ((measure_union_le _ _).trans (add_le_add_right hBadE _))
      intro a ha
      by_cases h : a ∈ Bad
      · exact Or.inr h
      · exact Or.inl (mem_thickening_iff.mpr ⟨g (Q a),ha,hNear a h⟩)
  have hGHP : compactGHP X.toPointedMeasured Y.toPointedMeasured ≤
      commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m :=
    csInf_le (CompactMeasuredComparison.ghp_cost_set_bddBelow X Y) ⟨m,hM,rfl⟩
  have hRep : compactGHPDistance (toCompactGHP X) (toCompactGHP Y) =
      compactGHP X.toPointedMeasured Y.toPointedMeasured := CompactGHPQuotient.representative_inf_eq X Y
  rw [hRep]
  refine hGHP.trans ?_
  change dist (f X.root) (g Y.root) + hausdorffDist (range f) (range g) +
    levyProkhorovDist (X.measure.map f) (Y.measure.map g) ≤ _
  have hRoot := hCross X.root Y.root u
  have hHaus' : hausdorffDist (range f) (range g) ≤ η + κ :=
    hHaus.trans_eq (by dsimp only [κ]; ring)
  change _ ≤ _ + η + τ + 3 * κ
  linarith only [hRoot,hHaus',hP]

/-- The expected bad mass and the exact matched root, net, and contour
errors control convergence in probability on varying compact fibres.
The measurable score uses only the two original fibrewise distances. -/
theorem finite_sphere_ghp_error_of_measurable_fibre_controls
    {Ω A : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (A n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (μ : ∀ n, Kernel (Ω n) (A n)) [∀ n, IsMarkovKernel (μ n)]
    (X Y : ∀ n, Ω n → CompactPointedMeasured)
    (z : ∀ n w, I → X n w) (p : ∀ n w, I → Y n w)
    (hp : ∀ n w, Function.Surjective (p n w))
    (η δ : ∀ n, Ω n → ℝ) (hη : ∀ n w, 0 ≤ η n w) (hδ : ∀ n w, 0 ≤ δ n w)
    (hNet : ∀ n w x, ∃ t, dist x (z n w t) ≤ η n w)
    (hDist : ∀ n w s t, |dist (z n w s) (z n w t) - dist (p n w s) (p n w t)| ≤ δ n w)
    (F : ∀ n w, A n → X n w) (Q : ∀ n w, A n → Y n w)
    (time : ∀ n, Ω n → A n → I) (u : ∀ n, Ω n → I)
    (hF : ∀ n w, Measurable (F n w)) (hQ : ∀ n w, Measurable (Q n w))
    (hX : ∀ n w, (μ n w).map (F n w) = (X n w).measure)
    (hY : ∀ n w, (μ n w).map (Q n w) = (Y n w).measure) :
    let areaErr n (w : Ω n × A n) :=
      dist (F n w.1 w.2) (z n w.1 (time n w.1 w.2)) +
        dist (p n w.1 (time n w.1 w.2)) (Q n w.1 w.2)
    let rootErr n w := dist (X n w).root (z n w (u n w)) + dist (p n w (u n w)) (Y n w).root
    (∀ n, Measurable (areaErr n)) →
    (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ μ n) {w | ε < areaErr n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < rootErr n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0)) →
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    ∀ ε > 0, Tendsto (fun n => P n {w | ε < dist (toCompactGHP (X n w)) (toCompactGHP (Y n w))})
      atTop (𝓝 0) := by
  intro areaErr rootErr hAreaBorel hArea hRoot hNetSmall hDistSmall _ ε hε
  let r := ε / 8
  have hr : 0 < r := div_pos hε (by norm_num)
  let c := ENNReal.ofReal r
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  let D (n : ℕ) := {w : Ω n × A n | r < areaErr n w}
  have hD (n : ℕ) : MeasurableSet (D n) := measurableSet_lt measurable_const (hAreaBorel n)
  let mass (n : ℕ) (w : Ω n) := μ n w (Prod.mk w ⁻¹' D n)
  have hM (n : ℕ) : Measurable (mass n) := Kernel.measurable_kernel_prodMk_left (hD n)
  have hCount : Tendsto (fun n => (∫⁻ ω, mass n ω ∂P n) / c) atTop (𝓝 0) := by
    have hInt (n : ℕ) : (∫⁻ ω, mass n ω ∂P n) = (P n ⊗ₘ μ n) (D n) :=
      (Measure.compProd_apply (hD n)).symm
    simp_rw [hInt]
    simpa only [div_eq_mul_inv,zero_mul] using ENNReal.Tendsto.div_const (hArea r hr) (Or.inr hc)
  have hMass : Tendsto (fun n => P n {w | c < mass n w}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCount (fun _ => bot_le) ?_
    intro n
    have hBound : P n {w | c ≤ mass n w} ≤ (∫⁻ w, mass n w ∂P n) / c :=
      meas_ge_le_lintegral_div (hM n).aemeasurable hc ENNReal.ofReal_ne_top
    have hSub : {w : Ω n | c < mass n w} ⊆ {w | c ≤ mass n w} := by
      intro w hw
      change c ≤ mass n w
      exact le_of_lt (show c < mass n w from hw)
    exact (measure_mono hSub).trans hBound
  have hBound := (((hRoot r hr).add (hNetSmall r hr)).add (hDistSmall r hr)).add hMass
  simp only [add_zero] at hBound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound (fun _ => bot_le) ?_
  intro n
  let U := {w | r < rootErr n w}
  let V := {w | r < η n w}
  let W := {w | r < δ n w}
  let J := {w | c < mass n w}
  have hSub : {w | ε < dist (toCompactGHP (X n w)) (toCompactGHP (Y n w))} ⊆
      ((U ∪ V) ∪ W) ∪ J := by
    intro w hw
    by_contra! hLarge
    simp only [mem_union,not_or] at hLarge
    obtain ⟨⟨⟨hRootW,hNetW⟩,hDistW⟩,hMassW⟩ := hLarge
    have hR : rootErr n w ≤ r := le_of_not_gt hRootW
    have hN : η n w ≤ r := le_of_not_gt hNetW
    have hC : δ n w ≤ r := le_of_not_gt hDistW
    have hB : μ n w {a | r < dist (F n w a) (z n w (time n w a)) +
        dist (p n w (time n w a)) (Q n w a)} ≤ ENNReal.ofReal r := le_of_not_gt hMassW
    have hGHP := finite_sphere_contour_ghp_le_of_sample_cost (X n w) (Y n w) (z n w) (p n w) (hp n w)
      (η n w) (δ n w) r r (hη n w) (hδ n w) hr hr.le (hNet n w) (hDist n w)
      (μ n w) (F n w) (Q n w) (time n w) (hF n w) (hQ n w) (hX n w) (hY n w) hB (u n w)
    have hw' : ε < compactGHPDistance (toCompactGHP (X n w)) (toCompactGHP (Y n w)) := hw
    change compactGHPDistance (toCompactGHP (X n w)) (toCompactGHP (Y n w)) ≤
      rootErr n w + η n w + r + 3 * (δ n w / 2 + r) at hGHP
    dsimp only [r] at hR hN hC hGHP
    linarith only [hε,hR,hN,hC,hGHP,hw']
  exact (measure_mono hSub).trans <| (measure_union_le _ _).trans <|
    add_le_add_left ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)) _

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Spectral.ActualFilledNormal
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot

local instance fibreLiftDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l

local instance fibreLiftFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

/-- The literal compact finite sphere conclusion of (Y.13) follows
from the actual labelled horocycle net, distortion, and two sampled
area–time errors. Both Borel compact readouts, the common metric, the
conditional Prokhorov step, and all measure pushforwards are proved. -/
theorem original_finite_sphere_ghp_law_and_coupled_error_of_labelled_errors_along_sizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (size : ℕ → ℕ)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (G : ∀ n, Ω n → SurfaceGroup) (hG : ∀ n, Measurable (G n))
    (l : ∀ n w, SL2Lift (Deck (G n w))) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (root : ∀ n, Ω n → ℍ) (hRoot : ∀ n, Measurable (root n))
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (tRoot uRoot : ∀ n, Ω n → I)
    (hCode : ∀ n, Measurable (code n)) (hURoot : ∀ n, Measurable (uRoot n))
    (hLaw : ∀ n, (P n).map (fun w => (code n w,uRoot n w)) =
      S.toMeasure.prod (volume : Measure I))
    (leaf : ∀ n, Ω n × I → ℍ) (hLeaf : ∀ n, Measurable (leaf n))
    (hKeep : ∀ n w t, OrbitSurface.projection (l n w).group (leaf n (w,t)) ∈
      range (originalSphereUnitCuspProjection (l n w).group))
    (K : ∀ n, Kernel (Ω n) (I × I × ℍ)) [∀ n, IsMarkovKernel (K n)]
    (hUniform : ∀ n w, (K n w).map Prod.fst = (volume : Measure I))
    (hPhysical : ∀ n w, (K n w).map (fun a => OrbitSurface.projection (l n w).group a.2.2) =
      (OrbitSurface.area (l n w).group univ)⁻¹ • OrbitSurface.area (l n w).group)
    (η δ : ∀ n, Ω n → ℝ) (hη : ∀ n w, 0 ≤ η n w) (hδ : ∀ n w, 0 ≤ δ n w) :
    let o n w := OrbitSurface.projection (l n w).group (root n w)
    let s (n : ℕ) := ((size n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    let X n w := originalSphereScaledTrimPointedMeasured (l n w).group (o n w) (hArea n w) (s n) (hs n)
    let R (w : LifetimeLabelPaths × I) := originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2
    let Y n w := R (code n w,uRoot n w)
    let z (n : ℕ) (w : Ω n) (t : I) : X n w :=
      ⟨OrbitSurface.projection (l n w).group (leaf n (w,t)),Or.inl (hKeep n w t)⟩
    let p (n : ℕ) (w : Ω n) (t : I) : Y n w := unitContourProjection (code n w) t
    let F (n : ℕ) (w : Ω n) (a : I × I × ℍ) : X n w :=
      originalSphereTrimProjection (l n w).group (o n w) (OrbitSurface.projection (l n w).group a.2.2)
    let areaErr n (w : Ω n × (I × I × ℍ)) :=
      dist (F n w.1 w.2) (z n w.1 w.2.2.1) + dist (p n w.1 w.2.2.1) (p n w.1 w.2.1)
    let rootErr n w := dist (X n w).root (z n w (tRoot n w)) +
      dist (p n w (tRoot n w)) (Y n w).root
    (∀ n w (x : X n w), x.val ∈ range (originalSphereUnitCuspProjection (l n w).group) →
      ∃ t, dist x (z n w t) ≤ η n w) →
    (∀ n w s t, |dist (z n w s) (z n w t) - dist (p n w s) (p n w t)| ≤ δ n w) →
    (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ K n) {w | ε < areaErr n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < rootErr n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0)) →
    let hB (n : ℕ) : Measurable (fun w => toCompactGHP (X n w)) :=
      measurable_originalSphereScaledTrimPointedMeasured (G n) (hG n) (l n)
        (root n) (hRoot n) (hArea n) (s n) (hs n)
    let U (n : ℕ) : ProbabilityMeasure CompactGHP :=
      ⟨(P n).map (fun w => toCompactGHP (X n w)),
        (Measure.isProbabilityMeasure_map_iff (hB n).aemeasurable).mpr inferInstance⟩
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
    Tendsto U atTop (𝓝 (V.map (fun w => toCompactGHP (R w)))) ∧
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < compactGHPDistance (toCompactGHP (X n w))
      (toCompactGHP (Y n w))}) atTop (𝓝 0)) := by
  intro o s hs X R Y z p F areaErr rootErr hNet hDist hSmallArea hSmallRoot hSmallNet hSmallDist hB U V
  let Q (n : ℕ) (w : Ω n) (a : I × I × ℍ) : Y n w := p n w a.1
  have hProj (n : ℕ) (w : Ω n) := OrbitSurface.measurable_projection (l n w).group
  have hClip n w : Measurable (originalSphereTrimProjection (l n w).group (o n w)) :=
    original_sphere_trim_projection_measurable (l n w).group (o n w)
  have hF n w : Measurable (F n w) := ((hClip n w).comp (hProj n w)).comp measurable_snd.snd
  have hP (n : ℕ) (w : Ω n) : Measurable (p n w) := by
    have hC : Continuous (p n w) := continuous_unitContourProjection (code n w)
    exact hC.measurable
  have hQ n w : Measurable (Q n w) := (hP n w).comp measurable_fst
  have hSurj n w : Function.Surjective (p n w) := finiteCodeProjection_surjective 1 (code n w).1 (code n w).2
  have hFMap n w : (K n w).map (F n w) = (X n w).measure := by
    let clip := originalSphereTrimProjection (l n w).group (o n w)
    let f (a : I × I × ℍ) := OrbitSurface.projection (l n w).group a.2.2
    change (K n w).map (clip ∘ f) =
      (1 : ℝ≥0∞) • ((OrbitSurface.area (l n w).group univ)⁻¹ • OrbitSurface.area (l n w).group).map clip
    have hm : Measurable f := (hProj n w).comp measurable_snd.snd
    have hclip : Measurable clip := hClip n w
    have hμ : (K n w).map f = (OrbitSurface.area (l n w).group univ)⁻¹ •
        OrbitSurface.area (l n w).group := hPhysical n w
    rw [← Measure.map_map hclip hm,hμ,one_smul]
  have hQMap n w : (K n w).map (Q n w) = (Y n w).measure := by
    change (K n w).map (p n w ∘ Prod.fst) =
      (1 : ℝ≥0∞) • finiteCodeVolume 1 zero_le_one (code n w).1 (code n w).2
    rw [← Measure.map_map (hP n w) measurable_fst,hUniform,one_smul]
    have hh := unitContourProjection_area (code n w)
    rw [ProbabilityMeasure.toMeasure_map] at hh
    exact hh
  have hScore (n : ℕ) : Measurable (areaErr n) := by
    obtain ⟨frames,T,hT,_,hFoot⟩ := exists_measurable_actual_unit_cusp_foot_dist (G n) (hG n) (l n)
    have hCanon (w : Ω n) := actual_unit_cusp_projector_unique (l n w).group (T w) _
      (hT w).2.2.2.2 (original_sphere_unit_projector_canonical (l n w).group)
    let A := Ω n × (I × I × ℍ)
    let φ (w : A) := (w.1,w.2.2.2,leaf n (w.1,w.2.2.1))
    let ψ (w : A) : MarkedContourPaths 1 := (code n w.1,w.2.2.1,w.2.1)
    have hφ : Measurable φ := measurable_fst.prodMk (measurable_snd.snd.snd.prodMk
      ((hLeaf n).comp (measurable_fst.prodMk measurable_snd.snd.fst)))
    have hψ : Measurable ψ :=
      ((hCode n).comp measurable_fst).prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst)
    let f (q : Ω n × ℍ × ℍ) := dist
      (T q.1 (OrbitSurface.projection (l n q.1).group q.2.1))
      (OrbitSurface.projection (l n q.1).group q.2.2)
    let g (q : MarkedContourPaths 1) :=
      (chainEDistance (finiteTreeSame 1 q.1.1) (finiteCost 1 q.1.2) q.2.1 q.2.2).toReal
    have hf : Measurable f := hFoot
    have hg : Measurable g := ENNReal.measurable_toReal.comp (measurable_marked_contour_chainEDistance 1)
    have he (w : A) : s n * f (φ w) + cWP * g (ψ w) = areaErr n w := by
      dsimp only [f,φ]
      rw [hCanon w.1]
      rfl
    have hMeas : Measurable (fun w : A => s n * f (φ w) + cWP * g (ψ w)) :=
      (measurable_const.mul (hf.comp hφ)).add (measurable_const.mul (hg.comp hψ))
    exact (funext he) ▸ hMeas
  let η' n w := η n w + rootErr n w
  have hRootNonneg n w : 0 ≤ rootErr n w := add_nonneg dist_nonneg dist_nonneg
  have hη' n w : 0 ≤ η' n w := add_nonneg (hη n w) (hRootNonneg n w)
  have hNet' (n : ℕ) (w : Ω n) (x : X n w) : ∃ t, dist x (z n w t) ≤ η' n w := by
    rcases x.property with hCore | hAtRoot
    · obtain ⟨t,ht⟩ := hNet n w x hCore
      exact ⟨t,ht.trans (le_add_of_nonneg_right (hRootNonneg n w))⟩
    · have he : x = (X n w).root := Subtype.ext (mem_singleton_iff.mp hAtRoot)
      subst x
      refine ⟨tRoot n w,?_⟩
      change _ ≤ η n w + (_ + _)
      linarith only [hη n w,dist_nonneg (x := p n w (tRoot n w)) (y := (Y n w).root)]
  have hSmallNet' (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => P n {w | ε < η' n w}) atTop (𝓝 0) := by
    have h := (hSmallNet (ε/2) (half_pos hε)).add (hSmallRoot (ε/2) (half_pos hε))
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
    intro n
    refine (measure_mono (t := {w | ε/2 < η n w} ∪ {w | ε/2 < rootErr n w}) ?_).trans (measure_union_le _ _)
    intro w hw
    by_contra hw'
    have hηw : η n w ≤ ε/2 := le_of_not_gt (fun h => hw' (Or.inl h))
    have hRw : rootErr n w ≤ ε/2 := le_of_not_gt (fun h => hw' (Or.inr h))
    change ε < η n w + rootErr n w at hw
    linarith only [hw,hηw,hRw]
  have hE := finite_sphere_ghp_error_of_measurable_fibre_controls P K X Y z p hSurj η' δ hη' hδ
    hNet' hDist F Q (fun _ _ a => a.2.1) tRoot hF hQ hFMap hQMap hScore hSmallArea
    hSmallRoot hSmallNet' hSmallDist
  have hBrown := measurable_originalMeasuredSphereLimitAt cWP actual_cWP_pos
  have hY (n : ℕ) : Measurable (fun w => toCompactGHP (Y n w)) :=
    hBrown.comp ((hCode n).prodMk (hURoot n))
  have hPush (n : ℕ) : (P n).map (fun w => toCompactGHP (Y n w)) =
      (V.map (fun w => toCompactGHP (R w))).toMeasure := by
    change (P n).map ((fun w => toCompactGHP (R w)) ∘ fun w => (code n w,uRoot n w)) = _
    rw [← Measure.map_map hBrown ((hCode n).prodMk (hURoot n)),hLaw]
    exact (ProbabilityMeasure.toMeasure_map V).symm
  exact ⟨compact_ghp_law_of_coupled_dist P _ _ hB hY _ hPush hE,hE⟩

/-- The consecutive-size form keeps the original public type. -/
theorem original_finite_sphere_ghp_law_and_coupled_error_of_labelled_errors
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (G : ∀ n, Ω n → SurfaceGroup) (hG : ∀ n, Measurable (G n))
    (l : ∀ n w, SL2Lift (Deck (G n w))) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (root : ∀ n, Ω n → ℍ) (hRoot : ∀ n, Measurable (root n))
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (tRoot uRoot : ∀ n, Ω n → I)
    (hCode : ∀ n, Measurable (code n)) (hURoot : ∀ n, Measurable (uRoot n))
    (hLaw : ∀ n, (P n).map (fun w => (code n w,uRoot n w)) =
      S.toMeasure.prod (volume : Measure I))
    (leaf : ∀ n, Ω n × I → ℍ) (hLeaf : ∀ n, Measurable (leaf n))
    (hKeep : ∀ n w t, OrbitSurface.projection (l n w).group (leaf n (w,t)) ∈
      range (originalSphereUnitCuspProjection (l n w).group))
    (K : ∀ n, Kernel (Ω n) (I × I × ℍ)) [∀ n, IsMarkovKernel (K n)]
    (hUniform : ∀ n w, (K n w).map Prod.fst = (volume : Measure I))
    (hPhysical : ∀ n w, (K n w).map (fun a => OrbitSurface.projection (l n w).group a.2.2) =
      (OrbitSurface.area (l n w).group univ)⁻¹ • OrbitSurface.area (l n w).group)
    (η δ : ∀ n, Ω n → ℝ) (hη : ∀ n w, 0 ≤ η n w) (hδ : ∀ n w, 0 ≤ δ n w) :
    let o n w := OrbitSurface.projection (l n w).group (root n w)
    let s (n : ℕ) := ((n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    let X n w := originalSphereScaledTrimPointedMeasured (l n w).group (o n w) (hArea n w) (s n) (hs n)
    let R (w : LifetimeLabelPaths × I) := originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2
    let Y n w := R (code n w,uRoot n w)
    let z (n : ℕ) (w : Ω n) (t : I) : X n w :=
      ⟨OrbitSurface.projection (l n w).group (leaf n (w,t)),Or.inl (hKeep n w t)⟩
    let p (n : ℕ) (w : Ω n) (t : I) : Y n w := unitContourProjection (code n w) t
    let F (n : ℕ) (w : Ω n) (a : I × I × ℍ) : X n w :=
      originalSphereTrimProjection (l n w).group (o n w) (OrbitSurface.projection (l n w).group a.2.2)
    let areaErr n (w : Ω n × (I × I × ℍ)) :=
      dist (F n w.1 w.2) (z n w.1 w.2.2.1) + dist (p n w.1 w.2.2.1) (p n w.1 w.2.1)
    let rootErr n w := dist (X n w).root (z n w (tRoot n w)) +
      dist (p n w (tRoot n w)) (Y n w).root
    (∀ n w (x : X n w), x.val ∈ range (originalSphereUnitCuspProjection (l n w).group) →
      ∃ t, dist x (z n w t) ≤ η n w) →
    (∀ n w s t, |dist (z n w s) (z n w t) - dist (p n w s) (p n w t)| ≤ δ n w) →
    (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ K n) {w | ε < areaErr n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < rootErr n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0)) →
    let hB (n : ℕ) : Measurable (fun w => toCompactGHP (X n w)) :=
      measurable_originalSphereScaledTrimPointedMeasured (G n) (hG n) (l n)
        (root n) (hRoot n) (hArea n) (s n) (hs n)
    let U (n : ℕ) : ProbabilityMeasure CompactGHP :=
      ⟨(P n).map (fun w => toCompactGHP (X n w)),
        (Measure.isProbabilityMeasure_map_iff (hB n).aemeasurable).mpr inferInstance⟩
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
    Tendsto U atTop (𝓝 (V.map (fun w => toCompactGHP (R w)))) ∧
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < compactGHPDistance (toCompactGHP (X n w))
      (toCompactGHP (Y n w))}) atTop (𝓝 0)) := by
  exact original_finite_sphere_ghp_law_and_coupled_error_of_labelled_errors_along_sizes id
    P G hG l root hRoot hArea S code tRoot uRoot hCode hURoot hLaw leaf hLeaf hKeep
    K hUniform hPhysical η δ hη hδ

/-- The compact law alone, keeping the previous public theorem. -/
theorem original_finite_sphere_ghp_law_of_labelled_errors
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (G : ∀ n, Ω n → SurfaceGroup) (hG : ∀ n, Measurable (G n))
    (l : ∀ n w, SL2Lift (Deck (G n w))) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (root : ∀ n, Ω n → ℍ) (hRoot : ∀ n, Measurable (root n))
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (tRoot uRoot : ∀ n, Ω n → I)
    (hCode : ∀ n, Measurable (code n)) (hURoot : ∀ n, Measurable (uRoot n))
    (hLaw : ∀ n, (P n).map (fun w => (code n w,uRoot n w)) =
      S.toMeasure.prod (volume : Measure I))
    (leaf : ∀ n, Ω n × I → ℍ) (hLeaf : ∀ n, Measurable (leaf n))
    (hKeep : ∀ n w t, OrbitSurface.projection (l n w).group (leaf n (w,t)) ∈
      range (originalSphereUnitCuspProjection (l n w).group))
    (K : ∀ n, Kernel (Ω n) (I × I × ℍ)) [∀ n, IsMarkovKernel (K n)]
    (hUniform : ∀ n w, (K n w).map Prod.fst = (volume : Measure I))
    (hPhysical : ∀ n w, (K n w).map (fun a => OrbitSurface.projection (l n w).group a.2.2) =
      (OrbitSurface.area (l n w).group univ)⁻¹ • OrbitSurface.area (l n w).group)
    (η δ : ∀ n, Ω n → ℝ) (hη : ∀ n w, 0 ≤ η n w) (hδ : ∀ n w, 0 ≤ δ n w) :
    let o n w := OrbitSurface.projection (l n w).group (root n w)
    let s (n : ℕ) := ((n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    let X n w := originalSphereScaledTrimPointedMeasured (l n w).group (o n w) (hArea n w) (s n) (hs n)
    let R (w : LifetimeLabelPaths × I) := originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2
    let Y n w := R (code n w,uRoot n w)
    let z (n : ℕ) (w : Ω n) (t : I) : X n w :=
      ⟨OrbitSurface.projection (l n w).group (leaf n (w,t)),Or.inl (hKeep n w t)⟩
    let p (n : ℕ) (w : Ω n) (t : I) : Y n w := unitContourProjection (code n w) t
    let F (n : ℕ) (w : Ω n) (a : I × I × ℍ) : X n w :=
      originalSphereTrimProjection (l n w).group (o n w) (OrbitSurface.projection (l n w).group a.2.2)
    let areaErr n (w : Ω n × (I × I × ℍ)) :=
      dist (F n w.1 w.2) (z n w.1 w.2.2.1) + dist (p n w.1 w.2.2.1) (p n w.1 w.2.1)
    let rootErr n w := dist (X n w).root (z n w (tRoot n w)) +
      dist (p n w (tRoot n w)) (Y n w).root
    (∀ n w (x : X n w), x.val ∈ range (originalSphereUnitCuspProjection (l n w).group) →
      ∃ t, dist x (z n w t) ≤ η n w) →
    (∀ n w s t, |dist (z n w s) (z n w t) - dist (p n w s) (p n w t)| ≤ δ n w) →
    (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ K n) {w | ε < areaErr n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < rootErr n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0)) →
    let hB (n : ℕ) : Measurable (fun w => toCompactGHP (X n w)) :=
      measurable_originalSphereScaledTrimPointedMeasured (G n) (hG n) (l n)
        (root n) (hRoot n) (hArea n) (s n) (hs n)
    let U (n : ℕ) : ProbabilityMeasure CompactGHP :=
      ⟨(P n).map (fun w => toCompactGHP (X n w)),
        (Measure.isProbabilityMeasure_map_iff (hB n).aemeasurable).mpr inferInstance⟩
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
    Tendsto U atTop (𝓝 (V.map (fun w => toCompactGHP (R w)))) := by
  intro o s hs X R Y z p F areaErr rootErr hNet hDist hSmallArea hSmallRoot hSmallNet hSmallDist hB U V
  exact (original_finite_sphere_ghp_law_and_coupled_error_of_labelled_errors P G hG l root hRoot hArea S code
    tRoot uRoot hCode hURoot hLaw leaf hLeaf hKeep K hUniform hPhysical η δ hη hδ hNet hDist
    hSmallArea hSmallRoot hSmallNet hSmallDist).1

end WP.V5.Brownian
