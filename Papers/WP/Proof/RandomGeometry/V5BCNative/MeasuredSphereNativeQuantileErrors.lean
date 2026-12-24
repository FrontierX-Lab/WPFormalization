import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereAreaTimeSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereConditionalLimit
import Papers.WP.Proof.Local.BallBorel.QuotientCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The cost of the same actual quantile area and root pairing, expressed
in the original metrics before a fibrewise choice of the common metric. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology ENNReal MatrixGroups UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel WP.V5.Stage1 WP.V5.Spectral.ActualFilledNormal
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding WP.V5.Brownian.Classical.ConditionalTransport
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

local instance errorLiftDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) : DiscreteTopology l.group :=
  CoherentLift.lift_discrete (Deck G) l

local instance errorLiftFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) : IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

/-- The original simultaneous area and contour cost tends to zero for
the literal quantile pairing of the original full-area sample. Its
conditional bad mass tends to zero in probability on the same source. -/
theorem original_sphere_quantile_error_of_leaf_inputs_along_sizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (l : ∀ n w, SL2Lift (Deck (Γ n w).val))
    [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths) (code : ∀ n, Ω n → LifetimeLabelPaths)
    (hCode : ∀ n, Measurable (code n)) (hLaw : ∀ n, (P n).map (code n) = S.toMeasure)
    (times : ∀ n, Ω n → Fin (size n+1) → I) (hTimes : ∀ n i, Measurable (fun w => times n w i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leaf : ∀ n, Ω n × I → ℍ) (hLeaf : ∀ n, Measurable (leaf n)) :
    let ρ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let iρ : ∀ n, IsMarkovKernel (ρ n) := fun n =>
      fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n) (hTimes n) (contourTime n) (hContour n)
    let scale (n : ℕ) := ((size n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let near (n : ℕ) (w : Ω n × (I × ℍ)) :=
      scale n * orbitDistance (Γ n w.1).val w.2.2 (leaf n (w.1,w.2.1))
    (let _ : ∀ n, IsMarkovKernel (ρ n) := iρ
     WeakInProbabilityToUniform P (fun n => (ρ n).fst)) →
    (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n) {w | ε < near n w}) atTop (𝓝 0)) →
    ∃ (R : ∀ n, Kernel (Ω n) (I × ℍ)) (_ : ∀ n, IsMarkovKernel (R n)),
      (∀ n, (R n).fst = Kernel.const (Ω n) (volume : Measure I)) ∧
      (∀ n w, (R n w).map (fun a => (quantile (ρ n).fst w a.1,a.2)) = ρ n w) ∧
      let φ (n : ℕ) (w : Ω n × (I × ℍ)) := (w.1,quantile (ρ n).fst w.1 w.2.1,w.2.2)
      let cost (n : ℕ) (w : Ω n × (I × ℍ)) :=
        let q := OrbitSurface.projection (l n w.1).group w.2.2
        scale n * dist q (originalSphereUnitCuspProjection (l n w.1).group q) +
          near n (φ n w) + cWP * (chainEDistance (finiteTreeSame 1 (code n w.1).1)
            (finiteCost 1 (code n w.1).2) (φ n w).2.1 w.2.1).toReal
      (∀ n, Measurable (cost n)) ∧
      (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ R n) {w | ε < cost n w}) atTop (𝓝 0)) ∧
      ∀ ε > 0, Tendsto (fun n => P n
        {w | ENNReal.ofReal ε < R n w {a | ε < cost n (w,a)}}) atTop (𝓝 0) := by
  intro ρ iρ scale near hWeak hNear
  let _ : ∀ n, IsMarkovKernel (ρ n) := iρ
  obtain ⟨R,hR,_,hU,_,hPair,hJoint,_,hQuant,_⟩ := conditional_resampling_convergence P ρ hWeak
  let _ : ∀ n, IsMarkovKernel (R n) := hR
  refine ⟨R,hR,hU,hPair,?_⟩
  intro φ cost
  let Q (n : ℕ) := P n ⊗ₘ R n
  let T (n : ℕ) (w : Ω n × (I × ℍ)) := (φ n w).2.1
  let U (n : ℕ) (w : Ω n × (I × ℍ)) := w.2.1
  let G (n : ℕ) (w : Ω n) := (Γ n w).val
  have hG (n : ℕ) : Measurable (G n) := measurable_subtype_coe.comp (hΓ n)
  have hφ (n : ℕ) : Measurable (φ n) := by
    exact measurable_fst.prodMk (((measurable_quantile (ρ n).fst).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have hN (n : ℕ) : Measurable (near n) :=
    measurable_const.mul (measurable_orbitDistance_of_measurable ((hG n).comp measurable_fst)
      measurable_snd.snd ((hLeaf n).comp (measurable_fst.prodMk measurable_snd.fst)))
  let depth (n : ℕ) (w : Ω n × (I × ℍ)) :=
    let q := OrbitSurface.projection (l n w.1).group w.2.2
    scale n * dist q (originalSphereUnitCuspProjection (l n w.1).group q)
  have hD (n : ℕ) : Measurable (depth n) := by
    obtain ⟨_,T₀,hT,_,hFoot⟩ := exists_measurable_actual_unit_cusp_foot_dist (G n) (hG n) (l n)
    have hCan (w : Ω n) : T₀ w = originalSphereUnitCuspProjection (l n w).group :=
      actual_unit_cusp_projector_unique (l n w).group (T₀ w) _
        (hT w).2.2.2.2 (original_sphere_unit_projector_canonical (l n w).group)
    let f (p : Ω n × ℍ × ℍ) : ℝ :=
      dist (T₀ p.1 (OrbitSurface.projection (l n p.1).group p.2.1))
        (OrbitSurface.projection (l n p.1).group p.2.2)
    have hf : Measurable f := hFoot
    let g (w : Ω n × (I × ℍ)) : Ω n × ℍ × ℍ := (w.1,w.2.2,w.2.2)
    have hg : Measurable g := measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.snd)
    have hfg : Measurable (f ∘ g) := hf.comp hg
    have hM : Measurable (fun w => scale n * (f ∘ g) w) := measurable_const.mul hfg
    have hEq : (fun w => scale n * (f ∘ g) w) = depth n := by
      funext w
      dsimp only [depth,f,g,Function.comp_def]
      rw [hCan w.1, dist_comm]
    exact hEq ▸ hM
  let B (n : ℕ) (w : Ω n × (I × ℍ)) :=
    cWP * (chainEDistance (finiteTreeSame 1 (code n w.1).1) (finiteCost 1 (code n w.1).2)
      (T n w) (U n w)).toReal
  have hB (n : ℕ) : Measurable (B n) := by
    let read (w : Ω n × (I × ℍ)) : MarkedContourPaths 1 := (code n w.1,T n w,U n w)
    let d (v : MarkedContourPaths 1) :=
      (chainEDistance (finiteTreeSame 1 v.1.1) (finiteCost 1 v.1.2) v.2.1 v.2.2).toReal
    have hRead : Measurable read := ((hCode n).comp measurable_fst).prodMk
      ((measurable_snd.fst.comp (hφ n)).prodMk measurable_snd.fst)
    have hd : Measurable d := ENNReal.measurable_toReal.comp (measurable_marked_contour_chainEDistance 1)
    change Measurable (fun w => cWP * d (read w))
    exact measurable_const.mul (hd.comp hRead)
  have hCost (n : ℕ) : Measurable (cost n) :=
    ((hD n).add ((hN n).comp (hφ n))).add (hB n)
  have hNearQ (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => Q n {w | ε < near n (φ n w)}) atTop (𝓝 0) := by
    refine (hNear ε hε).congr fun n => ?_
    rw [← hJoint n,Measure.map_apply (hφ n) (measurableSet_lt measurable_const (hN n))]
    rfl
  have hBase (n : ℕ) : (Q n).map (Prod.fst : Ω n × (I × ℍ) → Ω n) = P n := by
    ext E hE
    rw [Measure.map_apply measurable_fst hE]
    have he : (Prod.fst : Ω n × (I × ℍ) → Ω n) ⁻¹' E = E ×ˢ (univ : Set (I × ℍ)) := by
      ext w
      simp
    rw [he,Measure.compProd_apply_prod hE MeasurableSet.univ]
    simp only [measure_univ,lintegral_const,one_mul,Measure.restrict_apply_univ]
  have hCodeQ (n : ℕ) : (Q n).map (fun w : Ω n × (I × ℍ) => code n w.1) = S.toMeasure := by
    rw [show (fun w : Ω n × (I × ℍ) => code n w.1) = code n ∘ Prod.fst from rfl,
      ← Measure.map_map (hCode n) measurable_fst,hBase,hLaw]
  have hBrown := scaled_contour_quantile_dist_tendsto Q S.toMeasure (fun n w => code n w.1)
    (fun n => (hCode n).comp measurable_fst) hCodeQ T U cWP actual_cWP_pos hQuant
  let K n := tripleAreaTimeKernel (R n) (ρ n)
  have hK n := fullAreaLeafTime_tripleAreaTimeKernel_marginals (Γ n) (hΓ n) (l n)
    (times n) (hTimes n) (contourTime n) (hContour n) (R n) (hU n) (hPair n)
  let _ : ∀ n, IsMarkovKernel (K n) := fun n => (hK n).1
  let g (n : ℕ) (w : Ω n × (I × ℍ)) := (w.1,U n w,(φ n w).2.1,w.2.2)
  have hg (n : ℕ) : Measurable (g n) := measurable_fst.prodMk
    (measurable_snd.fst.prodMk ((measurable_snd.fst.comp (hφ n)).prodMk measurable_snd.snd))
  have hPK (n : ℕ) : P n ⊗ₘ K n = (Q n).map (g n) :=
    tripleAreaTimeKernel_joint_readout (P n) (R n) (ρ n)
  let L (n : ℕ) := ((size n+1:ℕ):ℝ)^(1/4:ℝ)
  have hL (n : ℕ) : 0 < L n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
  have hLim : Tendsto L atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp
    (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hSize))
  have hInv (n : ℕ) : scale n = (L n)⁻¹ := Real.rpow_neg (Nat.cast_nonneg _) _
  have hDepth := original_sphere_areaTime_scaled_depth_tendsto P K G hG l hArea
    (fun n => (hK n).2.2) L hL hLim
  have hDepthQ (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => Q n {w | ε < depth n w}) atTop (𝓝 0) := by
    refine (hDepth ε hε).congr fun n => ?_
    let D (w : Ω n × (I × I × ℍ)) :=
      let q := OrbitSurface.projection (l n w.1).group w.2.2.2
      dist q (originalSphereUnitCuspProjection (l n w.1).group q) / L n
    have hD' : Measurable D := by
      let p (w : Ω n × (I × I × ℍ)) : Ω n × (I × ℍ) := (w.1,w.2.1,w.2.2.2)
      have hp : Measurable p := measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)
      have he : D = depth n ∘ p := by
        funext w
        dsimp only [D,depth,p,Function.comp_def]
        rw [hInv,div_eq_mul_inv,mul_comm]
      rw [he]
      exact (hD n).comp hp
    change (P n ⊗ₘ K n) {w | ε < D w} = Q n {w | ε < depth n w}
    rw [hPK,Measure.map_apply (hg n) (measurableSet_lt measurable_const hD')]
    congr 1
    ext w
    change ε < D (g n w) ↔ ε < depth n w
    dsimp only [D,g,depth]
    rw [hInv,div_eq_mul_inv,mul_comm]
  have hTail (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => Q n {w | ε < cost n w}) atTop (𝓝 0) := by
    let a := ε / 3
    have ha : 0 < a := by positivity
    have hBound := ((hDepthQ a ha).add (hNearQ a ha)).add (hBrown a ha)
    simp only [add_zero] at hBound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound (fun _ => bot_le) ?_
    intro n
    let D := {w | a < depth n w}
    let N := {w | a < near n (φ n w)}
    let J := {w | a < B n w}
    have hSub : {w | ε < cost n w} ⊆ (D ∪ N) ∪ J := by
      intro w hw
      by_contra! h
      simp only [mem_union,not_or] at h
      obtain ⟨⟨hD₀,hN₀⟩,hJ₀⟩ := h
      have hD₁ : depth n w ≤ a := le_of_not_gt hD₀
      have hN₁ : near n (φ n w) ≤ a := le_of_not_gt hN₀
      have hJ₁ : B n w ≤ a := le_of_not_gt hJ₀
      change ε < depth n w + near n (φ n w) + B n w at hw
      dsimp only [a] at hD₁ hN₁ hJ₁
      linarith only [hD₁,hN₁,hJ₁,hw]
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) (le_refl _)))
  refine ⟨hCost,hTail,?_⟩
  intro ε hε
  let a := ENNReal.ofReal ε
  let E (n : ℕ) := {w : Ω n × (I × ℍ) | ε < cost n w}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const (hCost n)
  let mass (n : ℕ) (w : Ω n) := R n w (Prod.mk w ⁻¹' E n)
  have hM (n : ℕ) : Measurable (mass n) := Kernel.measurable_kernel_prodMk_left (hE n)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hInt (n : ℕ) : (∫⁻ w, mass n w ∂P n) = Q n (E n) :=
    (Measure.compProd_apply (hE n)).symm
  have hMean : Tendsto (fun n => (∫⁻ w, mass n w ∂P n) / a) atTop (𝓝 0) := by
    simp_rw [hInt]
    simpa only [div_eq_mul_inv,zero_mul] using ENNReal.Tendsto.div_const (hTail ε hε) (Or.inr ha)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMean (fun _ => bot_le) ?_
  intro n
  have hSub : {w : Ω n | a < mass n w} ⊆ {w : Ω n | a ≤ mass n w} := by
    intro w hw
    change a ≤ mass n w
    exact le_of_lt (show a < mass n w from hw)
  exact (measure_mono hSub).trans
    (meas_ge_le_lintegral_div (hM n).aemeasurable ha ENNReal.ofReal_ne_top)

end WP.V5.Brownian
