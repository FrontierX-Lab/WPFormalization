import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereLeafTimeKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereConditionalLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereContourModulus
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereTrimmedBorel

/-! The actual finite area-point/time sample in (Y.13), through the
literal conditional quantile construction and the same physical lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology unitInterval UpperHalfPlane MatrixGroups ENNReal ProbabilityTheory

namespace WP.V5.Brownian
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Stage1 WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient
open WP.V5.Brownian.Classical.ConditionalTransport

/-- The literal Borel Dirichlet sampler pushes to normalized original
area on every actual coherent SL lift of the same effective quotient. -/
theorem fullAreaUpstairsKernel_map_lift_projection (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    (fullAreaUpstairsKernel Γ).map (OrbitSurface.projection l.group) =
      (OrbitSurface.area l.group univ)⁻¹ • OrbitSurface.area l.group := by
  let D := (volume : Measure ℍ).restrict (dirichletDomain Γ.val)
  let π := OrbitSurface.projection l.group
  have hA : OrbitSurface.area l.group = D.map π :=
    OrbitSurface.area_eq_map_restrict l.group (dirichletDomain_isFundamental Γ.val l)
  have hP : Measurable π := OrbitSurface.measurable_projection l.group
  have hMass : OrbitSurface.area l.group univ = area Γ.val univ := by
    rw [hA, Measure.map_apply hP MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,area_univ]
  change (((area Γ.val univ)⁻¹ • D).map π) = _
  rw [Measure.map_smul _ hP.aemeasurable,hMass,hA]

/-- Conditional on the original surface and its code, extend the existing
quantile resampler by remembering both the initially uniform time and the
matched physical leaf time. The raw upstairs point is unchanged. -/
def tripleAreaTimeKernel {Ω : Type*} [MeasurableSpace Ω]
    (R ρ : Kernel Ω (I × ℍ)) : Kernel Ω (I × I × ℍ) :=
  ((Kernel.id : Kernel Ω Ω) ⊗ₖ R.comap (Prod.fst : Ω × Ω → Ω) measurable_fst).map
    (fun p : Ω × (I × ℍ) => (p.2.1,quantile ρ.fst p.1 p.2.1,p.2.2))

theorem tripleAreaTimeKernel_apply {Ω : Type*} [MeasurableSpace Ω]
    (R ρ : Kernel Ω (I × ℍ)) [IsMarkovKernel R] [IsMarkovKernel ρ] (ω : Ω) :
    tripleAreaTimeKernel R ρ ω =
      (R ω).map (fun a => (a.1,quantile ρ.fst ω a.1,a.2)) := by
  let f (p : Ω × (I × ℍ)) := (p.2.1,quantile ρ.fst p.1 p.2.1,p.2.2)
  have hf : Measurable f := measurable_snd.fst.prodMk
    (((measurable_quantile ρ.fst).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have hPoint : Measurable (f ∘ Prod.mk ω) := hf.comp measurable_prodMk_left
  ext s hs
  rw [tripleAreaTimeKernel, Kernel.map_apply' _ hf _ hs, Kernel.compProd_apply (hf hs), Kernel.id_apply,
    lintegral_dirac' ω (Kernel.measurable_kernel_prodMk_left' (hf hs) ω),
    Kernel.comap_apply _ (g := (Prod.fst : Ω × Ω → Ω)) measurable_fst]
  change (R ω) ((f ∘ Prod.mk ω) ⁻¹' s) = (R ω).map (f ∘ Prod.mk ω) s
  exact (Measure.map_apply hPoint hs).symm

/-- Sampling from the three-label kernel is precisely the current
conditional resampling measure with its derived matched time kept. -/
theorem tripleAreaTimeKernel_joint_readout {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (R ρ : Kernel Ω (I × ℍ))
    [IsMarkovKernel R] [IsMarkovKernel ρ] :
    P ⊗ₘ tripleAreaTimeKernel R ρ = (P ⊗ₘ R).map
      (fun p : Ω × (I × ℍ) => (p.1,p.2.1,quantile ρ.fst p.1 p.2.1,p.2.2)) := by
  let f (p : Ω × (I × ℍ)) := (p.1,p.2.1,quantile ρ.fst p.1 p.2.1,p.2.2)
  have hT : Measurable (fun p : Ω × (I × ℍ) => quantile ρ.fst p.1 p.2.1) :=
    (measurable_quantile ρ.fst).comp (measurable_fst.prodMk measurable_snd.fst)
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_snd.fst.prodMk (hT.prodMk measurable_snd.snd))
  have hR : IsMarkovKernel (tripleAreaTimeKernel R ρ) := by
    constructor
    intro ω
    rw [tripleAreaTimeKernel_apply]
    have hφ : Measurable (fun a : I × ℍ => (a.1,quantile ρ.fst ω a.1,a.2)) :=
      hf.snd.comp measurable_prodMk_left
    exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  let _ : IsMarkovKernel (tripleAreaTimeKernel R ρ) := hR
  ext s hs
  change (P ⊗ₘ tripleAreaTimeKernel R ρ) s = (P ⊗ₘ R).map f s
  rw [Measure.compProd_apply hs,Measure.map_apply hf hs,Measure.compProd_apply (hf hs)]
  congr with ω
  let g (a : I × ℍ) := (a.1,quantile ρ.fst ω a.1,a.2)
  have hg : Measurable g := hf.snd.comp measurable_prodMk_left
  rw [tripleAreaTimeKernel_apply,Measure.map_apply hg (measurable_prodMk_left hs)]
  rfl

/-- After the first original area point is fixed as the root, an
additional conditional area–time draw has the same joint law with the
original surface. Keeping the root in the sample space does not change
this exact annealed area marginal. -/
theorem areaTimeKernel_joint_forget_root {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Kernel Ω (I × ℍ)) [IsMarkovKernel R]
    (K : Kernel Ω (I × I × ℍ)) [IsMarkovKernel K] :
    ((P ⊗ₘ R) ⊗ₘ (K.comap (Prod.fst : Ω × (I × ℍ) → Ω) measurable_fst)).map
      (fun p : (Ω × (I × ℍ)) × (I × I × ℍ) => (p.1.1,p.2)) = P ⊗ₘ K := by
  let π : Ω × (I × ℍ) → Ω := Prod.fst
  let f (p : (Ω × (I × ℍ)) × (I × I × ℍ)) := (π p.1,p.2)
  have hf : Measurable f := measurable_fst.fst.prodMk measurable_snd
  have hπ : Measurable π := measurable_fst
  have hBase : (P ⊗ₘ R).map π = P := by
    ext s hs
    rw [Measure.map_apply hπ hs]
    have he : π ⁻¹' s = s ×ˢ (univ : Set (I × ℍ)) := by ext w; simp [π]
    rw [he,Measure.compProd_apply_prod hs MeasurableSet.univ]
    simp only [measure_univ,lintegral_const,one_mul]
    exact Measure.restrict_apply_univ _
  ext s hs
  rw [Measure.map_apply hf hs,Measure.compProd_apply (hf hs),Measure.compProd_apply hs]
  let g (ω : Ω) := K ω (Prod.mk ω ⁻¹' s)
  have hg : Measurable g := Kernel.measurable_kernel_prodMk_left (κ := K) hs
  change ∫⁻ a, (K.comap π hπ) a (Prod.mk a ⁻¹' f ⁻¹' s) ∂(P ⊗ₘ R) = ∫⁻ ω, g ω ∂P
  have he (a : Ω × (I × ℍ)) :
      (K.comap π hπ) a (Prod.mk a ⁻¹' f ⁻¹' s) = g (π a) := by
    rw [Kernel.comap_apply]
    rfl
  simp_rw [he]
  rw [← lintegral_map hg hπ,hBase]

/-- The extra time label leaves both original conditional marginals exact. -/
theorem tripleAreaTimeKernel_marginals {Ω : Type*} [MeasurableSpace Ω]
    (R ρ : Kernel Ω (I × ℍ)) [IsMarkovKernel R] [IsMarkovKernel ρ]
    (hUniform : R.fst = Kernel.const Ω (volume : Measure I))
    (hPair : ∀ ω, (R ω).map (fun p => (quantile ρ.fst ω p.1,p.2)) = ρ ω) :
    IsMarkovKernel (tripleAreaTimeKernel R ρ) ∧
      (∀ ω, (tripleAreaTimeKernel R ρ ω).map Prod.fst = (volume : Measure I)) ∧
      (∀ ω, (tripleAreaTimeKernel R ρ ω).map Prod.snd = ρ ω) := by
  have hMeas (ω : Ω) : Measurable (fun a : I × ℍ => (a.1,quantile ρ.fst ω a.1,a.2)) :=
    measurable_fst.prodMk (((measurable_quantile ρ.fst).comp
      (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  refine ⟨⟨fun ω => ?_⟩, ?_, ?_⟩
  · rw [tripleAreaTimeKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff (hMeas ω).aemeasurable).mpr inferInstance
  · intro ω
    rw [tripleAreaTimeKernel_apply,Measure.map_map measurable_fst (hMeas ω)]
    change (R ω).map Prod.fst = _
    rw [← Kernel.fst_apply,hUniform,Kernel.const_apply]
  · intro ω
    rw [tripleAreaTimeKernel_apply,Measure.map_map measurable_snd (hMeas ω)]
    exact hPair ω

/-- When the original rounded leaf-time sampling is used, the extended
quantile kernel has its physical marginal on the given literal SL orbit
surface and its uniform time on the same sample. -/
theorem fullAreaLeafTime_tripleAreaTimeKernel_marginals {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (l : ∀ ω, SL2Lift (Deck (Γ ω).val))
    [∀ ω, DiscreteTopology (l ω).group] [∀ ω, IsCancelSMul (l ω).group ℍ]
    (times : Ω → Fin (n + 1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) :
    let ρ := fullAreaLeafTimeKernel Γ hΓ times contourTime
    ∀ (R : Kernel Ω (I × ℍ)) [IsMarkovKernel R],
    R.fst = Kernel.const Ω (volume : Measure I) →
    (∀ ω, (R ω).map (fun p => (quantile ρ.fst ω p.1,p.2)) = ρ ω) →
    let K := tripleAreaTimeKernel R ρ
    IsMarkovKernel K ∧
      (∀ ω, (K ω).map Prod.fst = (volume : Measure I)) ∧
      (∀ ω, (K ω).map (fun a => OrbitSurface.projection (l ω).group a.2.2) =
        (OrbitSurface.area (l ω).group univ)⁻¹ • OrbitSurface.area (l ω).group) := by
  intro ρ R hR hUniform hPair K
  let _ : IsMarkovKernel ρ := fullAreaLeafTimeKernel_isMarkov Γ hΓ times hTimes contourTime hContour
  obtain ⟨hMarkov,hU,hKeep⟩ := tripleAreaTimeKernel_marginals R ρ hUniform hPair
  refine ⟨hMarkov,hU,?_⟩
  intro ω
  let π := OrbitSurface.projection (l ω).group
  have hπ : Measurable π := OrbitSurface.measurable_projection (l ω).group
  let f (a : I × ℍ) := π a.2
  have hf : Measurable f := hπ.comp measurable_snd
  change (K ω).map (f ∘ Prod.snd) = _
  rw [← Measure.map_map hf measurable_snd,hKeep]
  have hChoice : Measurable (fun z : ℍ => (nearestLeafTime (times ω) (contourTime (ω,z)),z)) :=
    (measurable_nearestLeafTime (fun _ : ℍ => times ω) (fun z => contourTime (ω,z))
      (fun _ => measurable_const) (hContour.comp measurable_prodMk_left)).prodMk measurable_id
  rw [fullAreaLeafTimeKernel_apply Γ hΓ times hTimes contourTime hContour,
    Measure.map_map hf hChoice]
  exact fullAreaUpstairsKernel_map_lift_projection (Γ ω) (l ω)

open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot

/-- The Brownian contribution to the paired area and root errors in
(Y.13) tends to zero from the matched-time error. The probabilities are
on the actual coupled source, and the same limiting contour law is used
for every index. -/
theorem scaled_contour_quantile_dist_tendsto {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (μ : Measure LifetimeLabelPaths) [IsFiniteMeasure μ]
    (code : ∀ n, Ω n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hLaw : ∀ n, (P n).map (code n) = μ)
    (T U : ∀ n, Ω n → I) (c : ℝ) (hc : 0 < c)
    (hTime : ∀ ε > 0, Tendsto (fun n => P n {w | ε ≤ |(T n w : ℝ) - U n w|}) atTop (𝓝 0)) :
    let d n w := c * (chainEDistance (finiteTreeSame 1 (code n w).1)
      (finiteCost 1 (code n w).2) (T n w) (U n w)).toReal
    ∀ ε > 0, Tendsto (fun n => P n {w | ε < d n w}) atTop (𝓝 0) := by
  intro d ε hε
  let a := ε / (3 * c)
  have ha : 0 < a := div_pos hε (by positivity)
  apply tendsto_order.mpr
  refine ⟨fun b hb => (not_lt_of_ge bot_le hb).elim,?_⟩
  intro b hb
  obtain ⟨b₀,hb₀,ht⟩ := exists_between hb
  obtain ⟨δ,hδ,hOsc⟩ := small_label_oscillation_event μ a ha b₀ hb₀
  let B n := {w : Ω n | δ ≤ |(T n w : ℝ) - U n w|}
  let C n := (code n) ⁻¹' labelOscillationEvent a δ
  have hC n : P n (C n) ≤ b₀ := by
    change (P n) ((code n) ⁻¹' labelOscillationEvent a δ) ≤ b₀
    rw [← Measure.map_apply (hCode n) (isOpen_labelOscillationEvent _ _).measurableSet,hLaw]
    exact hOsc
  have hSub n : {w : Ω n | ε < d n w} ⊆ B n ∪ C n := by
    intro w hw
    by_contra! hBad
    simp only [mem_union,not_or] at hBad
    obtain ⟨hT,hC⟩ := hBad
    have hδw : |(T n w : ℝ) - U n w| < δ := lt_of_not_ge (show ¬ δ ≤ _ from hT)
    have h := sphere_contour_dist_le_of_small_label_oscillation (code n w) a δ hC
      (T n w) (U n w) hδw
    have h' : d n w ≤ c * (3 * a) := mul_le_mul_of_nonneg_left h hc.le
    have he : c * (3 * a) = ε := by dsimp only [a]; field_simp [hc.ne']
    exact (not_lt_of_ge (h'.trans_eq he)) hw
  filter_upwards [(hTime δ hδ).eventually (gt_mem_nhds (tsub_pos_of_lt ht))] with n hn
  calc
    P n {w | ε < d n w} ≤ P n (B n) + P n (C n) := (measure_mono (hSub n)).trans (measure_union_le _ _)
    _ ≤ P n (B n) + b₀ := add_le_add_right (hC n) _
    _ < b := by
      rw [← tsub_add_cancel_of_le ht.le]
      exact ENNReal.add_lt_add_right (ne_top_of_lt ht) hn

section Depth
local instance areaTimeLiftDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l

local instance areaTimeLiftFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

/-- Under the original conditional area law of the actual joint sample,
the distance moved by the literal clipping map tends to zero in
probability at any diverging length scale. The leaf and uniform time
marks can have any dependence on that physical sample. -/
theorem original_sphere_areaTime_scaled_depth_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (K : ∀ n, Kernel (Ω n) (I × I × ℍ)) [∀ n, IsMarkovKernel (K n)]
    (G : ∀ n, Ω n → SurfaceGroup) (hG : ∀ n, Measurable (G n))
    (l : ∀ n w, SL2Lift (Deck (G n w))) [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (hPhysical : ∀ n w, (K n w).map (fun a => OrbitSurface.projection (l n w).group a.2.2) =
      (OrbitSurface.area (l n w).group univ)⁻¹ • OrbitSurface.area (l n w).group)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop) :
    let q (n : ℕ) (w : Ω n × (I × I × ℍ)) := OrbitSurface.projection (l n w.1).group w.2.2.2
    let depth (n : ℕ) (w : Ω n × (I × I × ℍ)) :=
      dist (q n w) (originalSphereUnitCuspProjection (l n w.1).group (q n w))
    ∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ K n) {w | ε < depth n w / L n}) atTop (𝓝 0) := by
  intro q depth ε hε
  have hLim : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(ε * L n)))) atTop (𝓝 0) := by
    have hW := tendsto_neg_atTop_atBot.comp (hScale.const_mul_atTop hε)
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp hW)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le) ?_
  intro n
  obtain ⟨_,T,hT,_,hFoot⟩ := exists_measurable_actual_unit_cusp_foot_dist (G n) (hG n) (l n)
  have hCan (w : Ω n) : T w = originalSphereUnitCuspProjection (l n w).group :=
    actual_unit_cusp_projector_unique (l n w).group (T w) _
      (hT w).2.2.2.2 (original_sphere_unit_projector_canonical (l n w).group)
  let B := {w : Ω n × (I × I × ℍ) | ε * L n < depth n w}
  have hDepth : Measurable (depth n) := by
    let g (w : Ω n × (I × I × ℍ)) := (w.1,w.2.2.2,w.2.2.2)
    let f (p : Ω n × ℍ × ℍ) := dist (T p.1 (OrbitSurface.projection (l n p.1).group p.2.1))
      (OrbitSurface.projection (l n p.1).group p.2.2)
    have hf : Measurable f := hFoot
    have hg : Measurable g := measurable_fst.prodMk (measurable_snd.snd.snd.prodMk measurable_snd.snd.snd)
    have he (w : Ω n × (I × I × ℍ)) : f (g w) = depth n w := by
      change dist (T w.1 (q n w)) (q n w) = depth n w
      rw [hCan w.1,dist_comm]
    have hfg : Measurable (f ∘ g) := hf.comp hg
    exact (funext he) ▸ hfg
  have hB : MeasurableSet B := measurableSet_lt measurable_const hDepth
  have he : {w : Ω n × (I × I × ℍ) | ε < depth n w / L n} = B := by
    ext w
    exact lt_div_iff₀ (hL n)
  change (P n ⊗ₘ K n) {w | ε < depth n w / L n} ≤ ENNReal.ofReal (Real.exp (-(ε * L n)))
  rw [he,Measure.compProd_apply hB]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (-(ε * L n)))) ?_).trans_eq ?_
  · intro w
    let π (a : I × I × ℍ) := OrbitSurface.projection (l n w).group a.2.2
    let T₀ := originalSphereUnitCuspProjection (l n w).group
    let E := {x | ε * L n < dist x (T₀ x)}
    have hπ : Measurable π := (OrbitSurface.measurable_projection _).comp measurable_snd.snd
    obtain ⟨hT₀,hTail⟩ := original_sphere_cusp_projection_depth (l n w).group (hArea n w)
    have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.dist hT₀)
    change K n w (π ⁻¹' E) ≤ _
    rw [← Measure.map_apply hπ hE, hPhysical n w]
    exact hTail _ (mul_nonneg hε.le (hL n).le)
  · rw [lintegral_const,measure_univ,mul_one]

end Depth

end WP.V5.Brownian
