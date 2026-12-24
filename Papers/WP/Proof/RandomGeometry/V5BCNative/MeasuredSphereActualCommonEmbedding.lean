import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereFullCommonArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualRootedGP
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereOriginalReadout

/-! One ambient metric for the original marked geometry, projected
probability, full probability, and Brownian sphere. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal unitInterval

namespace WP.V5.Brownian

open WP.V5.MeasuredGeometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- The same actual full-area coupling controls Hausdorff, root and both
area distances. The ambient contains the untrimmed surface isometrically,
and the marked compact source is its retained carrier with the very
same original area point added. -/
theorem original_finite_sphere_shared_area_root_embedding
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)]
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (s c : ℝ) (hs : 0 < s) (hc : 0 < c)
    (code : LifetimeLabelPaths) (u : I) (o : OrbitSurface Γ)
    (z : I → OrbitSurface Γ)
    (hKeep : ∀ t, z t ∈ range (originalSphereUnitCuspProjection Γ))
    (η δ r a : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hr : 0 < r) (ha : 0 ≤ a) :
    let X := originalSphereScaledFullPointedMeasured Γ o s hs
    let C := originalSphereScaledTrimPointedMeasured Γ o hArea s hs
    let Y := originalMeasuredSphereLimitAt c hc code u
    let p : I → Y := unitContourProjection code
    let T : X → X := originalSphereUnitCuspProjection Γ
    let z₀ : I → X := z
    (∀ x ∈ range T, ∃ j, dist x (z₀ j) ≤ η) →
    (∀ i j, |dist (z₀ i) (z₀ j) - dist (p i) (p j)| ≤ δ) →
    ∀ (μ : Measure (I × X)) (time : I × X → I),
    μ.map Prod.snd = X.measure →
    μ.map Prod.fst = (volume : Measure I) →
    (let cost (w : I × X) := dist w.2 (T w.2) + dist w.2 (z₀ (time w)) +
        dist (p (time w)) (p w.1)
     μ {w | a < cost w} ≤ ENNReal.ofReal a) →
    ∃ m : MetricSpace (X ⊕ Y),
      let _ : MetricSpace (X ⊕ Y) := m
      let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      let _ : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
      let l : X → X ⊕ Y := Sum.inl
      let f : Y → X ⊕ Y := Sum.inr
      let j : C → X ⊕ Y := fun q => l q.val
      let κ := δ/2+r
      Isometry l ∧ Isometry f ∧ Isometry j ∧
      (∀ t, dist (l (z₀ t)) (f (p t)) = κ) ∧
      j C.root = l X.root ∧
      hausdorffDist (range j) (range f) ≤ η+κ + dist X.root (T X.root) ∧
      dist (j C.root) (f Y.root) ≤ dist X.root (z₀ (time (u,X.root))) +
        dist (p (time (u,X.root))) Y.root + dist X.root (T X.root) + κ ∧
      levyProkhorovDist (X.measure.map l) (Y.measure.map f) ≤ a+κ ∧
      levyProkhorovDist (C.measure.map j) (Y.measure.map f) ≤ a+κ := by
  intro X C Y p T z₀ hNet hDist μ time hRaw hUniform hBad
  have hp : Function.Surjective p := finiteCodeProjection_surjective 1 code.1 code.2
  have hpM : Measurable p := (show Continuous p from continuous_unitContourProjection code).measurable
  have hTM : Measurable T := measurable_subtype_coe.comp
    (original_sphere_trim_projection_measurable Γ o)
  obtain ⟨m,hL,hR,hCross,hRoot,_,hHaus,hFull,hProjected⟩ :=
    finite_sphere_full_common_metric_area z₀ p hp hpM T hTM hKeep
      η δ r a hη hδ hr ha hNet hDist μ time hBad
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  let _ : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  let l : X → X ⊕ Y := Sum.inl
  let f : Y → X ⊕ Y := Sum.inr
  let k : C → X := Subtype.val
  let j : C → X ⊕ Y := l ∘ k
  have hk : Isometry k := Isometry.of_dist_eq fun _ _ => rfl
  have hj : Isometry j := hL.comp hk
  have hRange : range j = l '' (range T ∪ {X.root}) := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q.val,q.property,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨⟨q,hq⟩,rfl⟩
  have hU : μ.map (p ∘ Prod.fst) = Y.measure := by
    rw [← Measure.map_map hpM measurable_fst,hUniform]
    change (volume : Measure I).map p = (1 : ℝ≥0∞) • finiteCodeVolume 1 zero_le_one code.1 code.2
    rw [one_smul]
    have h := unitContourProjection_area code
    rw [ProbabilityMeasure.toMeasure_map] at h
    exact h
  have hC : C.measure.map k = X.measure.map T := by
    change ((1 : ℝ≥0∞) • (originalSphereTrimPointedMeasured Γ o hArea).measure).map
      (Subtype.val : originalSphereTrimCarrier Γ o → OrbitSurface Γ) = _
    rw [one_smul]
    exact (original_sphere_trim_measure_pushforward Γ o hArea).1
  have hYAmbient : μ.map (f ∘ p ∘ Prod.fst) = Y.measure.map f := by
    have hf : Measurable f := hR.continuous.measurable
    rw [← Measure.map_map hf (hpM.comp measurable_fst),hU]
  have hFullAmbient : μ.map (l ∘ Prod.snd) = X.measure.map l := by
    have hl : Measurable l := hL.continuous.measurable
    rw [← Measure.map_map hl measurable_snd,hRaw]
  have hTrimAmbient : μ.map (l ∘ T ∘ Prod.snd) = C.measure.map j := by
    have hl : Measurable l := hL.continuous.measurable
    rw [← Measure.map_map hl (hTM.comp measurable_snd),
      ← Measure.map_map hTM measurable_snd,hRaw,← hC,
      Measure.map_map hl hk.continuous.measurable]
  refine ⟨m,hL,hR,hj,hCross,rfl,hRange ▸ ?_,?_,?_,?_⟩
  · exact hHaus X.root
  · have h := hRoot (u,X.root)
    change dist (l X.root) (f Y.root) ≤ dist X.root (T X.root) +
      dist X.root (z₀ (time (u,X.root))) + dist (p (time (u,X.root))) Y.root + (δ/2+r) at h
    change dist (l X.root) (f Y.root) ≤ _
    linarith only [h]
  · rwa [hFullAmbient,hYAmbient] at hFull
  · rwa [hTrimAmbient,hYAmbient] at hProjected

end WP.V5.Brownian
