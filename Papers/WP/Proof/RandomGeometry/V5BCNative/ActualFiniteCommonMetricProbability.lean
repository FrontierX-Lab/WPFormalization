import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCoupledGridLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteSharedEmbeddingAt
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualCommonKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereNativeQuantileErrors

/-! A single ambient metric suffices for all original finite point,
Hausdorff and area comparisons with probability tending to one. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Metric ProbabilityTheory
open scoped Topology ENNReal NNReal MatrixGroups UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.MeasuredReroot WP.V5.Brownian.Classical.ConditionalTransport
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.CompleteFiniteType

attribute [local instance] strictCommonLiftDiscrete strictCommonLiftFree strictCommonLiftCusps

/-- One metric for the original full and projected area, both roots,
and the retained carrier with the original unprojected root. -/
def originalFiniteSharedMetricWithin
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (code : LifetimeLabelPaths) (u : I) (a : ℍ) (scale : ℝ) (hs : 0 < scale) (ε : ℝ) : Prop :=
  let Γ := (finiteStrictLift F t).group
  let o := OrbitSurface.projection Γ a
  let X := originalSphereScaledFullPointedMeasured Γ o scale hs
  let C := originalSphereScaledTrimPointedMeasured Γ o (finiteStrictLift_area_ne_top F t) scale hs
  let Y := originalMeasuredSphereLimitAt cWP actual_cWP_pos code u
  ∃ m : MetricSpace (X ⊕ Y),
    let _ : MetricSpace (X ⊕ Y) := m
    let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let _ : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
    let l : X → X ⊕ Y := Sum.inl
    let f : Y → X ⊕ Y := Sum.inr
    let j : C → X ⊕ Y := fun x => l x.val
    Isometry l ∧ Isometry f ∧ Isometry j ∧ j C.root = l X.root ∧
    hausdorffDist (range j) (range f) ≤ ε ∧ dist (l X.root) (f Y.root) ≤ ε ∧
    levyProkhorovDist (X.measure.map l) (Y.measure.map f) ≤ ε ∧
    levyProkhorovDist (C.measure.map j) (Y.measure.map f) ≤ ε

private theorem compProd_strict_base_event_le
    {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (P : Measure A) [IsProbabilityMeasure P] (R : Kernel A E) [IsMarkovKernel R] (B : Set A) :
    (P ⊗ₘ R) (Prod.fst ⁻¹' B) ≤ P B := by
  have hSub : (Prod.fst : A × E → A) ⁻¹' B ⊆ toMeasurable P B ×ˢ univ :=
    fun w hw => ⟨subset_toMeasurable P B hw,mem_univ _⟩
  refine (measure_mono hSub).trans_eq ?_
  rw [Measure.compProd_apply_prod (measurableSet_toMeasurable P B) MeasurableSet.univ]
  simp only [measure_univ,lintegral_const,one_mul,Measure.restrict_apply_univ,measure_toMeasurable]

/-- The original common comparison is realized on the quantile sample
itself. The physical sample has its full-area law and its very same
coordinate defines the marked compact space. -/
theorem actual_finite_indexed_shared_metric_in_probability
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (tree : ∀ n, Ω n → StrictFiniteTree 0)
    (hTree : ∀ n, Measurable (tree n))
    (hSource : StrictFiniteBCIndexedContourLeafInputs size F S Ω P tree hTree) :
    let s (n : ℕ) := ((size n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    ∃ (code : ∀ n, Ω n → LifetimeLabelPaths)
      (R : ∀ n, Kernel (Ω n) (I × ℍ)) (_ : ∀ n, IsMarkovKernel (R n)),
      (∀ n, Measurable (code n)) ∧
      (∀ n, (P n).map (code n) = S.toMeasure) ∧
      (∀ n, (R n).fst = Kernel.const (Ω n) (volume : Measure I)) ∧
      (∀ n w, (R n w).map Prod.snd = fullAreaUpstairsKernel (finiteCofiniteGroup F (tree n w))) ∧
      (∀ n, (P n ⊗ₘ R n).map (fun w : Ω n × (I × ℍ) => (code n w.1,w.2.1)) =
        S.toMeasure.prod (volume : Measure I)) ∧
      ∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ R n)
        {w | ¬originalFiniteSharedMetricWithin F (tree n w.1) (code n w.1) w.2.1 w.2.2 (s n) (hs n) ε})
        atTop (𝓝 0) := by
  intro s hs
  obtain ⟨code,times,contourTime,leaf,η,δ,hTimes,hContour,hCode,hLaw,hLeaf,hKeep,
    hη,hδ,hWeak,hNear,hNet,hDist,hEta,hDelta⟩ := hSource
  let G (n : ℕ) (w : Ω n) := finiteCofiniteGroup F (tree n w)
  let hG (n : ℕ) : Measurable (G n) := (measurable_finiteCofiniteGroup F).comp (hTree n)
  let L (n : ℕ) (w : Ω n) := finiteStrictLift F (tree n w)
  let hArea (n : ℕ) (w : Ω n) := finiteStrictLift_area_ne_top F (tree n w)
  let _ (n : ℕ) (w : Ω n) : Fintype (ParabolicCuspClass (L n w).group) :=
    strictCommonLiftCusps F (tree n w)
  let ρ n := fullAreaLeafTimeKernel (G n) (hG n) (times n) (contourTime n)
  let _ (n : ℕ) : IsMarkovKernel (ρ n) :=
    fullAreaLeafTimeKernel_isMarkov (G n) (hG n) (times n) (hTimes n) (contourTime n) (hContour n)
  obtain ⟨R,hR,hU,hPair,hCost,hTail,hBad⟩ :=
    original_sphere_quantile_error_of_leaf_inputs_along_sizes P size hSize G hG L hArea
      S code hCode hLaw times hTimes contourTime hContour leaf hLeaf hWeak hNear
  let _ : ∀ n, IsMarkovKernel (R n) := hR
  let Q n := P n ⊗ₘ R n
  let cost (n : ℕ) (w : Ω n × (I × ℍ)) :=
    let Γ := (L n w.1).group
    let q := OrbitSurface.projection Γ w.2.2
    let t := quantile (ρ n).fst w.1 w.2.1
    s n * dist q (originalSphereUnitCuspProjection Γ q) +
      s n * orbitDistance (G n w.1).val w.2.2 (leaf n (w.1,t)) +
      cWP * (chainEDistance (finiteTreeSame 1 (code n w.1).1) (finiteCost 1 (code n w.1).2) t w.2.1).toReal
  have hSnd (n : ℕ) (w : Ω n) : (R n w).map Prod.snd = fullAreaUpstairsKernel (G n w) :=
    fullAreaLeafTime_quantile_upstairs_marginal (G n) (hG n)
      (times n) (hTimes n) (contourTime n) (hContour n) (R n) (hPair n) w
  have hProduct (n : ℕ) : (Q n).map (fun w : Ω n × (I × ℍ) => (code n w.1,w.2.1)) =
      S.toMeasure.prod (volume : Measure I) := by
    rw [show Q n = P n ⊗ₘ R n from rfl,
      finite_sphere_uniform_parameter_map_code (P n) (R n) (hU n) (code n) (hCode n),hLaw]
  refine ⟨code,R,hR,hCode,hLaw,hU,hSnd,hProduct,?_⟩
  intro ε hε
  let r := ε / 4
  have hr : 0 < r := div_pos hε (by norm_num)
  let E (n : ℕ) := {w : Ω n × (I × ℍ) | r < cost n w}
  let N (n : ℕ) := {w | r < η n w}
  let D (n : ℕ) := {w | r < δ n w}
  let B (n : ℕ) := {w : Ω n | ENNReal.ofReal r < R n w {a | r < cost n (w,a)}}
  have hSum := (((hTail r hr).add (hEta r hr)).add (hDelta r hr)).add (hBad r hr)
  simp only [add_zero] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => bot_le) ?_
  intro n
  have hSub : {w | ¬ originalFiniteSharedMetricWithin F (tree n w.1) (code n w.1)
      w.2.1 w.2.2 (s n) (hs n) ε} ⊆ ((E n ∪ Prod.fst ⁻¹' N n) ∪ Prod.fst ⁻¹' D n) ∪ Prod.fst ⁻¹' B n := by
    intro w hw
    by_contra! hW
    simp only [mem_union,not_or,mem_preimage] at hW
    obtain ⟨⟨⟨hAt,hN⟩,hD⟩,hB⟩ := hW
    obtain ⟨ω,u,a⟩ := w
    have hAt' : cost n (ω,u,a) ≤ r := le_of_not_gt hAt
    have hN' : η n ω ≤ r := le_of_not_gt hN
    have hD' : δ n ω ≤ r := le_of_not_gt hD
    have hB' : R n ω {q | r < cost n (ω,q)} ≤ ENNReal.ofReal r := le_of_not_gt hB
    let Γ := (L n ω).group
    let π := OrbitSurface.projection Γ
    let o := π a
    let X := originalSphereScaledFullPointedMeasured Γ o (s n) (hs n)
    let Y := originalMeasuredSphereLimitAt cWP actual_cWP_pos (code n ω) u
    let T : X → X := originalSphereUnitCuspProjection Γ
    let p : I → Y := unitContourProjection (code n ω)
    let z : I → X := fun t => π (leaf n (ω,t))
    let read (q : I × ℍ) : I × X := (q.1,π q.2)
    let μ := (R n ω).map read
    let clock (v : I × X) := quantile (ρ n).fst ω v.1
    let costDown (v : I × X) := dist v.2 (T v.2) + dist v.2 (z (clock v)) +
      dist (p (clock v)) (p v.1)
    have hRead : Measurable read := measurable_fst.prodMk ((OrbitSurface.measurable_projection Γ).comp measurable_snd)
    have hClock : Measurable clock :=
      (measurable_quantile (ρ n).fst).comp (measurable_const.prodMk measurable_fst)
    have hT : Measurable T := measurable_subtype_coe.comp (original_sphere_trim_projection_measurable Γ o)
    have hp : Measurable p := (show Continuous p from continuous_unitContourProjection (code n ω)).measurable
    have hz : Measurable z := (OrbitSurface.measurable_projection Γ).comp
      ((hLeaf n).comp (measurable_const.prodMk measurable_id))
    let _ : SecondCountableTopology X :=
      (show SecondCountableTopology (OrbitSurface Γ) from inferInstance)
    have hCostDown : Measurable costDown :=
      ((measurable_snd.dist (hT.comp measurable_snd)).add
        (measurable_snd.dist (hz.comp hClock))).add ((hp.comp hClock).dist (hp.comp measurable_fst))
    have hScore (q : I × ℍ) : costDown (read q) = cost n (ω,q) := by
      let t := quantile (ρ n).fst ω q.1
      have hOrbit : dist (π q.2) (π (leaf n (ω,t))) =
          orbitDistance (G n ω).val q.2 (leaf n (ω,t)) := by
        change Metric.infDist q.2 (MulAction.orbit (L n ω).group (leaf n (ω,t))) = _
        rw [WP.V5.Task2.CriticalMoving.Joint.lift_orbit (G n ω).val (L n ω)]
        rfl
      change s n * dist (π q.2) (T (π q.2)) + s n * dist (π q.2) (π (leaf n (ω,t))) +
        cWP * (chainEDistance (finiteTreeSame 1 (code n ω).1) (finiteCost 1 (code n ω).2) t q.1).toReal = _
      rw [hOrbit]
    have hMass : μ {v | r < costDown v} ≤ ENNReal.ofReal r := by
      rw [show μ = (R n ω).map read from rfl,
        Measure.map_apply hRead (measurableSet_lt measurable_const hCostDown)]
      simpa only [preimage_ofPred_eq,hScore] using hB'
    obtain ⟨hu,ha,_⟩ := fullAreaLeafTime_quantile_orbit_marginals (G n) (hG n) (L n)
      (times n) (hTimes n) (contourTime n) (hContour n) (R n) (hU n) (hPair n) ω
    obtain ⟨m,hL,hR',hJ,_,hRootEq,hHaus,hRoot,hFull,hProj⟩ :=
      actual_finite_shared_area_root_embedding_at F (tree n ω) (code n ω) u a
        (s n) (hs n) (fun t => leaf n (ω,t)) (η n ω) (δ n ω) r r
        (hη n ω) (hδ n ω) hr hr.le (hKeep n ω) (hNet n ω) (hDist n ω) μ clock ha hu hMass
    have hScore' : costDown (u,o) ≤ r := (hScore (u,a)).trans_le hAt'
    have hDepth : dist X.root (T X.root) ≤ r :=
      (le_add_of_nonneg_right dist_nonneg).trans <| (le_add_of_nonneg_right dist_nonneg).trans hScore'
    apply hw
    refine ⟨m,hL,hR',hJ,hRootEq,hHaus.trans ?_,hRoot.trans ?_,hFull.trans ?_,hProj.trans ?_⟩
    · dsimp only [r] at hN' hD' hDepth ⊢
      linarith only [hε,hN',hD',hDepth]
    · have he : dist X.root (z (clock (u,X.root))) + dist (p (clock (u,X.root))) Y.root +
          dist X.root (T X.root) = costDown (u,o) := by
        have hXRoot : X.root = (o : X) := rfl
        have hYRoot : Y.root = p u := rfl
        rw [hXRoot,hYRoot]
        dsimp only [costDown]
        ring
      rw [he]
      dsimp only [r] at hD' hScore' ⊢
      linarith only [hε,hD',hScore']
    · dsimp only [r] at hD' ⊢
      linarith only [hε,hD']
    · dsimp only [r] at hD' ⊢
      linarith only [hε,hD']
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans
        (add_le_add (le_refl _) (compProd_strict_base_event_le (P n) (R n) (N n))))
        (compProd_strict_base_event_le (P n) (R n) (D n))))
      (compProd_strict_base_event_le (P n) (R n) (B n))))

/-- Each original sequence of samples admits the published further
subsequence on which the strict WP root and normalized Brownian root
are realized by one area pairing and one common metric at every
error threshold with probability tending to one. -/
theorem actual_finite_shared_metric_of_BC_coupled_leaf_grid_sources
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (hBC : BCFiniteCoupledLeafGridSources F S) :
    ∀ (sub : ℕ → ℕ), StrictMono sub →
      ∃ (further : ℕ → ℕ), StrictMono further ∧
        ∃ (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n)),
          let _ := mΩ
          let size n := sub (further n) + 1
          let s (n : ℕ) := ((size n+1:ℕ):ℝ)^(-(1/4:ℝ))
          let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
          ∃ (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
            (tree : ∀ n, Ω n → StrictFiniteTree 0) (_ : ∀ n, Measurable (tree n))
            (code : ∀ n, Ω n → LifetimeLabelPaths)
            (R : ∀ n, Kernel (Ω n) (I × ℍ)) (_ : ∀ n, IsMarkovKernel (R n)),
            (∀ n, (P n).map (tree n) = strictFiniteBCTreeLaw (size n)) ∧
            (∀ n, Measurable (code n)) ∧
            (∀ n w, (R n w).map Prod.snd =
              fullAreaUpstairsKernel (finiteCofiniteGroup F (tree n w))) ∧
            (∀ n, (P n ⊗ₘ R n).map (fun w : Ω n × (I × ℍ) => (code n w.1,w.2.1)) =
              S.toMeasure.prod (volume : Measure I)) ∧
            ∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ R n)
              {w | ¬originalFiniteSharedMetricWithin F (tree n w.1) (code n w.1) w.2.1 w.2.2
                (s n) (hs n) ε}) atTop (𝓝 0) := by
  intro sub hSub
  obtain ⟨further,hFurther,Ω,mΩ,hData⟩ :=
    strictFiniteBCFurtherSubsequenceSources_of_coupled_leaf_grid F S hBC sub hSub
  let _ := mΩ
  obtain ⟨P,hP,tree,hTree,hTreeLaw,hInputs⟩ := hData
  let _ := hP
  let size n := sub (further n) + 1
  have hSize : Tendsto size atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (hSub.tendsto_atTop.comp hFurther.tendsto_atTop)
  obtain ⟨code,R,hR,hCode,_,_,hPhysical,hUniform,hLimit⟩ :=
    actual_finite_indexed_shared_metric_in_probability size hSize F S Ω P tree hTree hInputs
  exact ⟨further,hFurther,Ω,mΩ,P,hP,tree,hTree,code,R,hR,hTreeLaw,hCode,hPhysical,hUniform,hLimit⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
