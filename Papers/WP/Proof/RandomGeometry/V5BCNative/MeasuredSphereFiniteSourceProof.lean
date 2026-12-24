import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereAreaTimeSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereFibreComparison
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereFullGPTransfer
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereGlobalGPBorel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The same-source area, projection, and rerooting argument of (Y.13).
The hypotheses are the published BC finite labelled distance convergence,
horocycle net, and unprojected conditional leaf-time estimates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal MatrixGroups UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian
open WP.V5.MeasuredGeometry WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel WP.V5.Stage1
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.Classical.ConditionalTransport

local instance finiteSourceLiftDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l

local instance finiteSourceLiftFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

private theorem strict_tail_add_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (f g : ∀ n, Ω n → ℝ)
    (hF : ∀ ε > 0, Tendsto (fun n => P n {w | ε < f n w}) atTop (𝓝 0))
    (hG : ∀ ε > 0, Tendsto (fun n => P n {w | ε < g n w}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => P n {w | ε < f n w + g n w}) atTop (𝓝 0) := by
  intro ε hε
  have h := (hF (ε/2) (half_pos hε)).add (hG (ε/2) (half_pos hε))
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  refine (measure_mono (t := {w | ε/2 < f n w} ∪ {w | ε/2 < g n w}) ?_).trans (measure_union_le _ _)
  intro w hw
  by_contra! hW
  simp only [mem_union,not_or] at hW
  have hf : f n w ≤ ε/2 := le_of_not_gt (show ¬ ε/2 < f n w from hW.1)
  have hg : g n w ≤ ε/2 := le_of_not_gt (show ¬ ε/2 < g n w from hW.2)
  change ε < f n w + g n w at hw
  linarith only [hw,hf,hg]

private theorem lifted_dist_of_representatives (G : SurfaceGroup) (l : SL2Lift (Deck G)) (x y : ℍ) :
    dist (OrbitSurface.projection l.group x) (OrbitSurface.projection l.group y) = orbitDistance G x y := by
  change Metric.infDist x (MulAction.orbit l.group y) = _
  rw [WP.V5.Task2.CriticalMoving.Joint.lift_orbit G l]
  rfl

private def scaledFiniteMarkedContourDistance (v : MarkedContourPaths 1) : ℝ :=
  cWP * (chainEDistance (finiteTreeSame 1 v.1.1) (finiteCost 1 v.1.2) v.2.1 v.2.2).toReal

private theorem measurable_scaledFiniteMarkedContourDistance : Measurable scaledFiniteMarkedContourDistance := by
  let d (v : MarkedContourPaths 1) :=
    (chainEDistance (finiteTreeSame 1 v.1.1) (finiteCost 1 v.1.2) v.2.1 v.2.2).toReal
  have hd : Measurable d := ENNReal.measurable_toReal.comp (measurable_marked_contour_chainEDistance 1)
  exact measurable_const.mul hd

private abbrev FiniteRootSample (Ω : Type*) := Ω × (I × ℍ)

private def sampledFiniteSphereProbability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Kernel Ω (I × ℍ))
    (hR : IsMarkovKernel R) (X : Ω × (I × ℍ) → CompactGHP) (hX : Measurable X) :
    ProbabilityMeasure CompactGHP := by
  let _ : IsMarkovKernel R := hR
  exact ⟨(P ⊗ₘ R).map X, (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance⟩

private def originalFiniteContourLeafConclusion
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (l : ∀ n w, SL2Lift (Deck (Γ n w).val)) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths)
    (times : ∀ n, Ω n → Fin (n+1) → I) (hTimes : ∀ n i, Measurable (fun w => times n w i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leaf : ∀ n, Ω n × I → ℍ)
    (η δ : ∀ n, Ω n → ℝ) : Prop :=
    let s (n : ℕ) := ((n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    let ρ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let Iρ : ∀ n, IsMarkovKernel (ρ n) := fun n =>
      fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n) (hTimes n) (contourTime n) (hContour n)
    let codeDist (n : ℕ) (w : Ω n) (t u : I) := scaledFiniteMarkedContourDistance (code n w,t,u)
    let near (n : ℕ) (w : Ω n) (t : I) (x : ℍ) := s n * orbitDistance (Γ n w).val x (leaf n (w,t))
    (let _ : ∀ n, IsMarkovKernel (ρ n) := Iρ
     WeakInProbabilityToUniform P (fun n => (ρ n).fst)) →
    (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n) {w | ε < near n w.1 w.2.1 w.2.2}) atTop (𝓝 0)) →
    (∀ n w (x : OrbitSurface (l n w).group), x ∈ range (originalSphereUnitCuspProjection (l n w).group) →
      ∃ t, s n * dist x (OrbitSurface.projection (l n w).group (leaf n (w,t))) ≤ η n w) →
    (∀ n w t u, |near n w u (leaf n (w,t)) - codeDist n w t u| ≤ δ n w) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0)) →
    ∃ (R : ∀ n, Kernel (Ω n) (I × ℍ)) (hR : ∀ n, IsMarkovKernel (R n)),
      (∀ n w, (R n w).map (fun p => (quantile (ρ n).fst w p.1,p.2)) = ρ n w) ∧
      let A n := Ω n × (I × ℍ)
      let X (n : ℕ) (w : A n) := toCompactGHP
        (originalSphereScaledTrimPointedMeasured (l n w.1).group
          (OrbitSurface.projection (l n w.1).group w.2.2) (hArea n w.1) (s n) (hs n))
      ∃ hX : ∀ n, Measurable (X n),
        let U (n : ℕ) := sampledFiniteSphereProbability (P n) (R n) (hR n) (X n) (hX n)
        let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
        Tendsto U atTop (𝓝 (V.map (fun w => toCompactGHP
          (originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2))))

private def originalFiniteContourLeafFullConclusionAlongSizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (size : ℕ → ℕ)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (l : ∀ n w, SL2Lift (Deck (Γ n w).val)) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths)
    (times : ∀ n, Ω n → Fin (size n+1) → I) (hTimes : ∀ n i, Measurable (fun w => times n w i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leaf : ∀ n, Ω n × I → ℍ)
    (η δ : ∀ n, Ω n → ℝ) : Prop :=
    let s (n : ℕ) := ((size n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    let ρ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let Iρ : ∀ n, IsMarkovKernel (ρ n) := fun n =>
      fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n) (hTimes n) (contourTime n) (hContour n)
    let codeDist (n : ℕ) (w : Ω n) (t u : I) := scaledFiniteMarkedContourDistance (code n w,t,u)
    let near (n : ℕ) (w : Ω n) (t : I) (x : ℍ) := s n * orbitDistance (Γ n w).val x (leaf n (w,t))
    (let _ : ∀ n, IsMarkovKernel (ρ n) := Iρ
     WeakInProbabilityToUniform P (fun n => (ρ n).fst)) →
    (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n) {w | ε < near n w.1 w.2.1 w.2.2}) atTop (𝓝 0)) →
    (∀ n w (x : OrbitSurface (l n w).group), x ∈ range (originalSphereUnitCuspProjection (l n w).group) →
      ∃ t, s n * dist x (OrbitSurface.projection (l n w).group (leaf n (w,t))) ≤ η n w) →
    (∀ n w t u, |near n w u (leaf n (w,t)) - codeDist n w t u| ≤ δ n w) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0)) →
    ∃ (R : ∀ n, Kernel (Ω n) (I × ℍ)) (hR : ∀ n, IsMarkovKernel (R n)),
      (∀ n w, (R n w).map (fun p => (quantile (ρ n).fst w p.1,p.2)) = ρ n w) ∧
      (∀ n, (R n).fst = Kernel.const (Ω n) (volume : Measure I)) ∧
      let A n := Ω n × (I × ℍ)
      let X (n : ℕ) (w : A n) := toCompactGHP
        (originalSphereScaledTrimPointedMeasured (l n w.1).group
          (OrbitSurface.projection (l n w.1).group w.2.2) (hArea n w.1) (s n) (hs n))
      ∃ hX : ∀ n, Measurable (X n),
        let U (n : ℕ) := sampledFiniteSphereProbability (P n) (R n) (hR n) (X n) (hX n)
        let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
        Tendsto U atTop (𝓝 (V.map (fun w => toCompactGHP
          (originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2)))) ∧
        ∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ R n) {w : A n | ε < compactGP
          (originalSphereScaledFullPointedMeasured (l n w.1).group
            (OrbitSurface.projection (l n w.1).group w.2.2) (s n) (hs n))
          (originalMeasuredSphereLimitAt cWP actual_cWP_pos (code n w.1) w.2.1).toPointedMeasured})
          atTop (𝓝 0)

private def originalFiniteContourLeafFullConclusion
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (l : ∀ n w, SL2Lift (Deck (Γ n w).val)) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths)
    (times : ∀ n, Ω n → Fin (n+1) → I) (hTimes : ∀ n i, Measurable (fun w => times n w i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leaf : ∀ n, Ω n × I → ℍ)
    (η δ : ∀ n, Ω n → ℝ) : Prop :=
  originalFiniteContourLeafFullConclusionAlongSizes id P Γ hΓ l hArea S code times hTimes
    contourTime hContour leaf η δ

/-- Under the jointly realized finite labelled inputs of BC §8.5–8.7,
(Y.13) holds for the original area-rooted and area-trimmed compact WP
surfaces. The conditional area coupling, physical root, auxiliary
area–time coupling and Brownian quantile root are constructed together. -/
theorem original_finite_sphere_ghp_law_and_full_gp_error_of_contour_leaf_inputs_along_sizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (l : ∀ n w, SL2Lift (Deck (Γ n w).val)) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hCodeLaw : ∀ n, (P n).map (code n) = S.toMeasure)
    (times : ∀ n, Ω n → Fin (size n+1) → I) (hTimes : ∀ n i, Measurable (fun w => times n w i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leaf : ∀ n, Ω n × I → ℍ) (hLeaf : ∀ n, Measurable (leaf n))
    (hKeep : ∀ n w t, OrbitSurface.projection (l n w).group (leaf n (w,t)) ∈
      range (originalSphereUnitCuspProjection (l n w).group))
    (η δ : ∀ n, Ω n → ℝ) (hη : ∀ n w, 0 ≤ η n w) (hδ : ∀ n w, 0 ≤ δ n w):
    originalFiniteContourLeafFullConclusionAlongSizes size P Γ hΓ l hArea S code times hTimes contourTime hContour leaf η δ := by
  unfold originalFiniteContourLeafFullConclusionAlongSizes
  intro s hs ρ Iρ codeDist near hWeak hNear hNet hDist hEta hDelta
  let _ : ∀ n, IsMarkovKernel (ρ n) := Iρ
  obtain ⟨R,hR,_,hUniform,_,hPair,hJoint,_,hQuant,_⟩ := conditional_resampling_convergence P ρ hWeak
  let _ : ∀ n, IsMarkovKernel (R n) := hR
  let Q (n : ℕ) : Measure (FiniteRootSample (Ω n)) := P n ⊗ₘ R n
  let _ : ∀ n, IsProbabilityMeasure (Q n) := fun n => inferInstanceAs (IsProbabilityMeasure (P n ⊗ₘ R n))
  let G (n : ℕ) (w : FiniteRootSample (Ω n)) := (Γ n w.1).val
  have hG (n : ℕ) : Measurable (G n) := measurable_subtype_coe.comp ((hΓ n).comp measurable_fst)
  let T (n : ℕ) (w : FiniteRootSample (Ω n)) := quantile (ρ n).fst w.1 w.2.1
  let U (n : ℕ) (w : FiniteRootSample (Ω n)) := w.2.1
  have hMap (n : ℕ) : (Q n).map (fun w : FiniteRootSample (Ω n) => (code n w.1,U n w)) =
      S.toMeasure.prod (volume : Measure I) := by
    rw [finite_sphere_uniform_parameter_map_code (P n) (R n) (hUniform n) (code n) (hCode n),hCodeLaw]
  have hBase (n : ℕ) : (Q n).map (Prod.fst : FiniteRootSample (Ω n) → Ω n) = P n := by
    ext B hB
    rw [Measure.map_apply measurable_fst hB]
    have he : (Prod.fst : FiniteRootSample (Ω n) → Ω n) ⁻¹' B = B ×ˢ (univ : Set (I × ℍ)) := by ext w; simp
    rw [he,Measure.compProd_apply_prod hB MeasurableSet.univ]
    simp only [measure_univ,lintegral_const,one_mul]
    exact Measure.restrict_apply_univ _
  have hCodeQ (n : ℕ) : (Q n).map (fun w : FiniteRootSample (Ω n) => code n w.1) = S.toMeasure := by
    change (Q n).map (code n ∘ Prod.fst) = _
    rw [← Measure.map_map (hCode n) measurable_fst,hBase,hCodeLaw]
  have hNearB (n : ℕ) : Measurable (fun w : FiniteRootSample (Ω n) => near n w.1 w.2.1 w.2.2) :=
    measurable_const.mul (measurable_orbitDistance_of_measurable (hG n) measurable_snd.snd
      ((hLeaf n).comp (measurable_fst.prodMk measurable_snd.fst)))
  have hRaw (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => Q n {w | ε < near n w.1 (T n w) w.2.2}) atTop (𝓝 0) := by
    refine (hNear ε hε).congr fun n => ?_
    let f (w : FiniteRootSample (Ω n)) := (w.1,T n w,w.2.2)
    have hT : Measurable (T n) :=
      (measurable_quantile (ρ n).fst).comp (measurable_fst.prodMk measurable_snd.fst)
    have hf : Measurable f := measurable_fst.prodMk (hT.prodMk measurable_snd.snd)
    have hE : MeasurableSet {w : FiniteRootSample (Ω n) | ε < near n w.1 w.2.1 w.2.2} :=
      measurableSet_lt measurable_const (hNearB n)
    rw [← hJoint n,Measure.map_apply hf hE]
    rfl
  have hBrown := scaled_contour_quantile_dist_tendsto Q S.toMeasure (fun n w => code n w.1)
    (fun n => (hCode n).comp measurable_fst) hCodeQ T U cWP actual_cWP_pos hQuant
  let K n := tripleAreaTimeKernel (R n) (ρ n)
  have hK n := fullAreaLeafTime_tripleAreaTimeKernel_marginals (Γ n) (hΓ n) (l n)
    (times n) (hTimes n) (contourTime n) (hContour n) (R n) (hUniform n) (hPair n)
  let _ : ∀ n, IsMarkovKernel (K n) := fun n => (hK n).1
  have hKU n := (hK n).2.1
  have hKP n := (hK n).2.2
  let J (n : ℕ) : Kernel (FiniteRootSample (Ω n)) (I × I × ℍ) := (K n).comap (Prod.fst : FiniteRootSample (Ω n) → Ω n) measurable_fst
  let _ : ∀ n, IsMarkovKernel (J n) := fun n =>
    inferInstanceAs (IsMarkovKernel ((K n).comap (Prod.fst : Ω n × (I × ℍ) → Ω n) measurable_fst))
  let f (n : ℕ) (w : FiniteRootSample (Ω n)) := (w.1,U n w,T n w,w.2.2)
  let g (n : ℕ) (w : FiniteRootSample (Ω n) × (I × I × ℍ)) := (w.1.1,w.2)
  have hf (n : ℕ) : Measurable (f n) := measurable_fst.prodMk (measurable_snd.fst.prodMk
    (((measurable_quantile (ρ n).fst).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd))
  have hg (n : ℕ) : Measurable (g n) := measurable_fst.fst.prodMk measurable_snd
  have hJ (n : ℕ) : (Q n ⊗ₘ J n).map (g n) = P n ⊗ₘ K n := areaTimeKernel_joint_forget_root (P n) (R n) (K n)
  have hPK (n : ℕ) : P n ⊗ₘ K n = (Q n).map (f n) := tripleAreaTimeKernel_joint_readout (P n) (R n) (ρ n)
  let D₁ (n : ℕ) (w : Ω n × (I × I × ℍ)) := near n w.1 w.2.2.1 w.2.2.2
  let observation (n : ℕ) (w : Ω n × (I × I × ℍ)) : MarkedContourPaths 1 := (code n w.1,w.2.2.1,w.2.1)
  let D₂ (n : ℕ) := scaledFiniteMarkedContourDistance ∘ observation n
  have hD₁ (n : ℕ) : Measurable (D₁ n) := by
    let B := Ω n × (I × I × ℍ)
    let Γ₀ (w : B) := (Γ n w.1).val
    let w₀ (w : B) := w.2.2.2
    let z (w : B) := leaf n (w.1,w.2.2.1)
    have hΓ₀ : Measurable Γ₀ := measurable_subtype_coe.comp ((hΓ n).comp measurable_fst)
    have hw₀ : Measurable w₀ := measurable_snd.snd.snd
    have hz : Measurable z := (hLeaf n).comp (measurable_fst.prodMk measurable_snd.snd.fst)
    have hReal : Measurable (fun w : B => orbitDistance (Γ₀ w) (w₀ w) (z w)) :=
      measurable_orbitDistance_of_measurable hΓ₀ hw₀ hz
    exact measurable_const.mul hReal
  have hD₂ (n : ℕ) : Measurable (D₂ n) := by
    have hObs : Measurable (observation n) :=
      ((hCode n).comp measurable_fst).prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst)
    exact measurable_scaledFiniteMarkedContourDistance.comp hObs
  have hAD₁ (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => (Q n ⊗ₘ J n) {w | ε < D₁ n (g n w)}) atTop (𝓝 0) := by
    refine (hRaw ε hε).congr fun n => ?_
    have hB : MeasurableSet {w | ε < D₁ n w} := measurableSet_lt measurable_const (hD₁ n)
    exact (calc
      (Q n ⊗ₘ J n) (g n ⁻¹' {w | ε < D₁ n w}) = (P n ⊗ₘ K n) {w | ε < D₁ n w} := by
        rw [← hJ n,Measure.map_apply (hg n) hB]
      _ = (Q n) (f n ⁻¹' {w | ε < D₁ n w}) := by rw [hPK n,Measure.map_apply (hf n) hB]).symm
  have hAD₂ (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => (Q n ⊗ₘ J n) {w | ε < D₂ n (g n w)}) atTop (𝓝 0) := by
    refine (hBrown ε hε).congr fun n => ?_
    have hB : MeasurableSet {w | ε < D₂ n w} := measurableSet_lt measurable_const (hD₂ n)
    exact (calc
      (Q n ⊗ₘ J n) (g n ⁻¹' {w | ε < D₂ n w}) = (P n ⊗ₘ K n) {w | ε < D₂ n w} := by
        rw [← hJ n,Measure.map_apply (hg n) hB]
      _ = (Q n) (f n ⁻¹' {w | ε < D₂ n w}) := by rw [hPK n,Measure.map_apply (hf n) hB]).symm
  let L (n : ℕ) := ((size n+1:ℕ):ℝ)^(1/4:ℝ)
  have hL (n : ℕ) : 0 < L n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
  have hLim : Tendsto L atTop atTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hSize))
  have hInv (n : ℕ) : s n = (L n)⁻¹ := Real.rpow_neg (Nat.cast_nonneg _) _
  have hDepth := original_sphere_areaTime_scaled_depth_tendsto Q J G hG (fun n w => l n w.1)
    (fun n w => hArea n w.1) (fun n w => hKP n w.1) L hL hLim
  let B (n : ℕ) (m : FiniteRootSample (Ω n) × (I × I × ℍ)) :=
    let x := OrbitSurface.projection (l n m.1.1).group m.2.2.2
    dist x (originalSphereUnitCuspProjection (l n m.1.1).group x) / L n
  have hSum := strict_tail_add_tendsto (fun n => Q n ⊗ₘ J n) B
    (fun n w => D₁ n (g n w) + D₂ n (g n w)) hDepth
    (strict_tail_add_tendsto (fun n => Q n ⊗ₘ J n) _ _ hAD₁ hAD₂)
  have hRoot := strict_tail_add_tendsto Q (fun n w => near n w.1 (T n w) w.2.2)
    (fun n w => codeDist n w.1 (T n w) (U n w)) hRaw hBrown
  have hBaseEvent (n : ℕ) (E : Set (Ω n)) : Q n (Prod.fst ⁻¹' E) ≤ P n E := by
    refine (measure_mono (t := Prod.fst ⁻¹' (toMeasurable (P n) E))
      (preimage_mono (subset_toMeasurable (P n) E))).trans_eq ?_
    rw [← Measure.map_apply measurable_fst (measurableSet_toMeasurable (P n) E),hBase,measure_toMeasurable]
  have hLiftNet (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => Q n {w | ε < η n w.1}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hEta ε hε) (fun _ => bot_le)
      (fun n => hBaseEvent n {w | ε < η n w})
  have hLiftDelta (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => Q n {w | ε < δ n w.1}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hDelta ε hε) (fun _ => bot_le)
      (fun n => hBaseEvent n {w | ε < δ n w})
  let hX (n : ℕ) := measurable_originalSphereScaledTrimPointedMeasured (G n) (hG n)
    (fun w => l n w.1) (fun w => w.2.2) measurable_snd.snd (fun w => hArea n w.1) (s n) (hs n)
  refine ⟨R,hR,hPair,hUniform,hX,?_⟩
  refine And.imp id
    (original_finite_sphere_full_gp_error_of_trimmed_coupling_along_sizes size hSize Q (fun n w => (l n w.1).group)
      (fun n w => hArea n w.1) (fun n w => OrbitSurface.projection (l n w.1).group w.2.2)
      (fun n w => originalMeasuredSphereLimitAt cWP actual_cWP_pos (code n w.1) (U n w)))
    (original_finite_sphere_ghp_law_and_coupled_error_of_labelled_errors_along_sizes size Q G hG (fun n w => l n w.1)
    (fun _ w => w.2.2) (fun _ => measurable_snd.snd) (fun n w => hArea n w.1) S
    (fun n w => code n w.1) T U (fun n => (hCode n).comp measurable_fst) (fun _ => measurable_snd.fst) hMap
    (fun n w => leaf n (w.1.1,w.2)) (fun n => (hLeaf n).comp (measurable_fst.fst.prodMk measurable_snd))
    (fun n w t => hKeep n w.1 t) J (fun n w => hKU n w.1) (fun n w => hKP n w.1)
    (fun n w => η n w.1) (fun n w => δ n w.1) (fun n w => hη n w.1) (fun n w => hδ n w.1)
    ?_ ?_ ?_ ?_ hLiftNet hLiftDelta)
  · intro n w x hx
    exact hNet n w.1 x.val hx
  · intro n w t u
    change |s n * dist (OrbitSurface.projection (l n w.1).group (leaf n (w.1,t)))
      (OrbitSurface.projection (l n w.1).group (leaf n (w.1,u))) - codeDist n w.1 t u| ≤ δ n w.1
    rw [lifted_dist_of_representatives (Γ n w.1).val]
    exact hDist n w.1 t u
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hSum ε hε) (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    intro m hm
    let Γ₀ := (l n m.1.1).group
    let x := OrbitSurface.projection Γ₀ m.2.2.2
    let y := OrbitSurface.projection Γ₀ (leaf n (m.1.1,m.2.2.1))
    let P₀ := originalSphereUnitCuspProjection Γ₀
    change ε < s n * dist (P₀ x) y + codeDist n m.1.1 m.2.2.1 m.2.1 at hm
    change ε < dist x (P₀ x) / L n + (near n m.1.1 m.2.2.1 m.2.2.2 + codeDist n m.1.1 m.2.2.1 m.2.1)
    have hT : s n * dist (P₀ x) y ≤ s n * (dist x (P₀ x) + dist x y) := by
      apply mul_le_mul_of_nonneg_left _ (hs n).le
      rw [dist_comm x (P₀ x)]
      exact dist_triangle _ _ _
    have hD : s n * dist x y = near n m.1.1 m.2.2.1 m.2.2.2 :=
      congrArg (s n * ·) (lifted_dist_of_representatives (Γ n m.1.1).val (l n m.1.1) _ _)
    have hSc : s n * dist x (P₀ x) = dist x (P₀ x) / L n := by
      rw [hInv n,div_eq_mul_inv,mul_comm]
    rw [mul_add,hD,hSc] at hT
    linarith only [hm,hT]
  · intro ε hε
    refine (hRoot ε hε).congr fun n => ?_
    congr 1
    ext w
    change ε < near n w.1 (T n w) w.2.2 + codeDist n w.1 (T n w) (U n w) ↔
      ε < s n * dist (OrbitSurface.projection (l n w.1).group w.2.2)
        (OrbitSurface.projection (l n w.1).group (leaf n (w.1,T n w))) + codeDist n w.1 (T n w) (U n w)
    rw [lifted_dist_of_representatives (Γ n w.1).val]

/-- The original consecutive-size compact law and full-area GP error. -/
theorem original_finite_sphere_ghp_law_and_full_gp_error_of_contour_leaf_inputs
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (l : ∀ n w, SL2Lift (Deck (Γ n w).val)) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hCodeLaw : ∀ n, (P n).map (code n) = S.toMeasure)
    (times : ∀ n, Ω n → Fin (n+1) → I) (hTimes : ∀ n i, Measurable (fun w => times n w i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leaf : ∀ n, Ω n × I → ℍ) (hLeaf : ∀ n, Measurable (leaf n))
    (hKeep : ∀ n w t, OrbitSurface.projection (l n w).group (leaf n (w,t)) ∈
      range (originalSphereUnitCuspProjection (l n w).group))
    (η δ : ∀ n, Ω n → ℝ) (hη : ∀ n w, 0 ≤ η n w) (hδ : ∀ n w, 0 ≤ δ n w):
    originalFiniteContourLeafFullConclusion P Γ hΓ l hArea S code times hTimes contourTime hContour leaf η δ := by
  exact original_finite_sphere_ghp_law_and_full_gp_error_of_contour_leaf_inputs_along_sizes
    id tendsto_id P Γ hΓ l hArea S code hCode hCodeLaw times hTimes contourTime hContour leaf hLeaf
    hKeep η δ hη hδ

/-- The compact finite source law, keeping the original public type. -/
theorem original_finite_sphere_ghp_law_of_contour_leaf_inputs
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (l : ∀ n w, SL2Lift (Deck (Γ n w).val)) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hCodeLaw : ∀ n, (P n).map (code n) = S.toMeasure)
    (times : ∀ n, Ω n → Fin (n+1) → I) (hTimes : ∀ n i, Measurable (fun w => times n w i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leaf : ∀ n, Ω n × I → ℍ) (hLeaf : ∀ n, Measurable (leaf n))
    (hKeep : ∀ n w t, OrbitSurface.projection (l n w).group (leaf n (w,t)) ∈
      range (originalSphereUnitCuspProjection (l n w).group))
    (η δ : ∀ n, Ω n → ℝ) (hη : ∀ n w, 0 ≤ η n w) (hδ : ∀ n w, 0 ≤ δ n w):
    originalFiniteContourLeafConclusion P Γ hΓ l hArea S code times hTimes contourTime hContour leaf η δ := by
  unfold originalFiniteContourLeafConclusion
  intro s hs ρ Iρ codeDist near hWeak hNear hNet hDist hEta hDelta
  have h := original_finite_sphere_ghp_law_and_full_gp_error_of_contour_leaf_inputs
    P Γ hΓ l hArea S code hCode hCodeLaw times hTimes contourTime hContour leaf hLeaf hKeep η δ hη hδ
  unfold originalFiniteContourLeafFullConclusion at h
  obtain ⟨R,hR,hPair,_,hX,hLaw,_⟩ := h hWeak hNear hNet hDist hEta hDelta
  exact ⟨R,hR,hPair,hX,hLaw⟩

private def sampledFullGPProbability {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Kernel Ω (I × ℍ))
    (hR : IsMarkovKernel R) (X : Ω × (I × ℍ) → CompleteFiniteGP) (hX : Measurable X) :
    ProbabilityMeasure CompleteFiniteGP := by
  let _ : IsMarkovKernel R := hR
  exact ⟨(P ⊗ₘ R).map X,(Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance⟩

private def originalFiniteContourLeafGlobalConclusion
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (l : ∀ n w, SL2Lift (Deck (Γ n w).val)) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths)
    (times : ∀ n, Ω n → Fin (n+1) → I) (hTimes : ∀ n i, Measurable (fun w => times n w i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leaf : ∀ n, Ω n × I → ℍ)
    (η δ : ∀ n, Ω n → ℝ) : Prop :=
    let s (n : ℕ) := ((n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    let ρ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let Iρ : ∀ n, IsMarkovKernel (ρ n) := fun n =>
      fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n) (hTimes n) (contourTime n) (hContour n)
    let codeDist (n : ℕ) (w : Ω n) (t u : I) := scaledFiniteMarkedContourDistance (code n w,t,u)
    let near (n : ℕ) (w : Ω n) (t : I) (x : ℍ) := s n * orbitDistance (Γ n w).val x (leaf n (w,t))
    (let _ : ∀ n, IsMarkovKernel (ρ n) := Iρ
     WeakInProbabilityToUniform P (fun n => (ρ n).fst)) →
    (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n) {w | ε < near n w.1 w.2.1 w.2.2}) atTop (𝓝 0)) →
    (∀ n w (x : OrbitSurface (l n w).group), x ∈ range (originalSphereUnitCuspProjection (l n w).group) →
      ∃ t, s n * dist x (OrbitSurface.projection (l n w).group (leaf n (w,t))) ≤ η n w) →
    (∀ n w t u, |near n w u (leaf n (w,t)) - codeDist n w t u| ≤ δ n w) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0)) →
    ∃ (R : ∀ n, Kernel (Ω n) (I × ℍ)) (hR : ∀ n, IsMarkovKernel (R n)),
      (∀ n w, (R n w).map (fun p => (quantile (ρ n).fst w p.1,p.2)) = ρ n w) ∧
      (∀ n, (R n).fst = Kernel.const (Ω n) (volume : Measure I)) ∧
      let A n := Ω n × (I × ℍ)
      let X (n : ℕ) (w : A n) := toCompleteFiniteGP
        (originalSphereCompleteFiniteGP (Γ n w.1) (l n w.1) w.2.2 (s n) (hs n))
      ∃ hX : ∀ n, Measurable (X n),
        let U (n : ℕ) := sampledFullGPProbability (P n) (R n) (hR n) (X n) (hX n)
        let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
        Tendsto U atTop (𝓝 (V.map (fun w => toCompleteFiniteGP (compactCompleteFinitePointed
          (originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2)))))

/-- On the exact same original conditional area sample, (Y.13)
also yields convergence of the untrimmed finite WP probability laws
in global pointed GP. Its source conditions are the same published
Budd–Curien labelled estimates used for the compact conclusion. -/
theorem original_finite_sphere_global_gp_law_of_contour_leaf_inputs
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (l : ∀ n w, SL2Lift (Deck (Γ n w).val)) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hCodeLaw : ∀ n, (P n).map (code n) = S.toMeasure)
    (times : ∀ n, Ω n → Fin (n+1) → I) (hTimes : ∀ n i, Measurable (fun w => times n w i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leaf : ∀ n, Ω n × I → ℍ) (hLeaf : ∀ n, Measurable (leaf n))
    (hKeep : ∀ n w t, OrbitSurface.projection (l n w).group (leaf n (w,t)) ∈
      range (originalSphereUnitCuspProjection (l n w).group))
    (η δ : ∀ n, Ω n → ℝ) (hη : ∀ n w, 0 ≤ η n w) (hδ : ∀ n w, 0 ≤ δ n w):
    originalFiniteContourLeafGlobalConclusion P Γ hΓ l hArea S code times hTimes contourTime hContour leaf η δ := by
  unfold originalFiniteContourLeafGlobalConclusion
  intro s hs ρ Iρ codeDist near hWeak hNear hNet hDist hEta hDelta
  have h := original_finite_sphere_ghp_law_and_full_gp_error_of_contour_leaf_inputs
    P Γ hΓ l hArea S code hCode hCodeLaw times hTimes contourTime hContour leaf hLeaf hKeep η δ hη hδ
  unfold originalFiniteContourLeafFullConclusion at h
  obtain ⟨R,hR,hPair,hUniform,_,_,hError⟩ := h hWeak hNear hNet hDist hEta hDelta
  let _ : ∀ n, IsMarkovKernel (R n) := hR
  let Q (n : ℕ) : Measure (FiniteRootSample (Ω n)) := P n ⊗ₘ R n
  let _ : ∀ n, IsProbabilityMeasure (Q n) := fun n => inferInstanceAs (IsProbabilityMeasure (P n ⊗ₘ R n))
  let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
  let mark (n : ℕ) (w : FiniteRootSample (Ω n)) := (code n w.1,w.2.1)
  have hm (n : ℕ) : Measurable (mark n) := ((hCode n).comp measurable_fst).prodMk measurable_snd.fst
  have hLaw (n : ℕ) : (Q n).map (mark n) = V.toMeasure := by
    rw [finite_sphere_uniform_parameter_map_code (P n) (R n) (hUniform n) (code n) (hCode n),hCodeLaw] <;> rfl
  obtain ⟨hX,hLimit⟩ := original_finite_sphere_global_gp_law_of_coupled_error Q
    (fun n w => Γ n w.1) (fun n => (hΓ n).comp measurable_fst) (fun n w => l n w.1)
    (fun _ w => w.2.2) (fun _ => measurable_snd.snd) V mark hm hLaw hError
  exact ⟨R,hR,hPair,hUniform,hX,hLimit⟩

end WP.V5.Brownian
