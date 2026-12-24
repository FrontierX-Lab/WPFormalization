import Papers.WP.Proof.Probability.OriginalWienerKilledMarkov

/-! Conditioning the original one-dimensional Wiener path on its terminal
height. The full compact bridge residual is independent of that height. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure

/-- Remove the straight line to the observed endpoint from the original path. -/
def wienerCompactBridge (T : ℝ≥0) (w : WienerPath) : C(Iic T, ℝ) :=
  ⟨fun t => w t.val - ((t.val:ℝ)/(T:ℝ))*w T, by fun_prop⟩

private theorem compact_time (T : ℝ≥0) : CompactSpace (Iic T) :=
  isCompact_iff_compactSpace.mp (by rw [show Iic T = Icc 0 T by ext t; simp [zero_le]]; exact isCompact_Icc)

theorem measurable_wienerCompactBridge (T : ℝ≥0) : Measurable (wienerCompactBridge T) := by
  let _ : CompactSpace (Iic T) := compact_time T
  exact ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval t.val).sub
      (measurable_const.mul (ContinuousMap.measurable_eval T))

/-- The actual terminal Wiener value and the centered compact bridge have
independent laws. -/
theorem indepFun_wienerTerminal_compactBridge (T : ℝ≥0) (hT : 0 < T) :
    IndepFun (fun w : WienerPath => w T) (wienerCompactBridge T) W := by
  classical
  let _ : CompactSpace (Iic T) := compact_time T
  let B (s : ℝ≥0) (w : WienerPath) := w s
  let X (w : WienerPath) (_ : Unit) := B T w
  let Y (w : WienerPath) (t : Iic T) := wienerCompactBridge T w t
  let hW := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  let E (I : Finset ℝ≥0) (s : ℝ≥0) (hs : s ∈ I) : (I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj ⟨s,hs⟩
  have hGaussian : IsGaussianProcess
      (Sum.elim (fun i : Unit => fun w => X w i) (fun j : Iic T => fun w => Y w j)) W := by
    apply hW.isGaussianProcess.of_isGaussianProcess
    rintro (i | j)
    · exact ⟨{T}, E _ T (by simp), by simp [E, X, B]⟩
    · let t := j.val
      let I : Finset ℝ≥0 := {t,T}
      refine ⟨I, E I t (by simp [I]) - ((t:ℝ)/(T:ℝ)) • E I T (by simp [I]), ?_⟩
      simp [E, Y, t, wienerCompactBridge]
  have hLp (s : ℝ≥0) : MemLp (B s) 2 W := (hW.hasLaw_eval s).hasGaussianLaw.memLp_two
  have hX (i : Unit) : AEMeasurable (fun w => X w i) W :=
    (ContinuousMap.measurable_eval T).aemeasurable
  have hY (j : Iic T) : AEMeasurable (fun w => Y w j) W :=
    ((ContinuousMap.measurable_eval j).comp (measurable_wienerCompactBridge T)).aemeasurable
  have hCov (i : Unit) (j : Iic T) : cov[fun w => X w i, fun w => Y w j; W] = 0 := by
    let t := j.val
    let c := (t:ℝ)/(T:ℝ)
    change cov[B T, B t - c • B T; W] = 0
    rw [covariance_sub_right (hLp T) (hLp t) ((hLp T).const_smul c),
      covariance_smul_right]
    change cov[(fun w : WienerPath => w T), (fun w => w t); W] -
      c * cov[(fun w : WienerPath => w T), (fun w => w T); W] = 0
    rw [hW.covariance_eval, hW.covariance_eval, min_eq_right j.property, min_self]
    have hTreal : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    dsimp only [c]
    field_simp
    ring
  have hInd := (IsGaussianProcess.indepFun_of_covariance_eq_zero hGaussian hX hY hCov).comp
    (measurable_pi_apply ()) measurable_id
  let coePath (g : C(Iic T,ℝ)) : Iic T → ℝ := g
  change IndepFun (fun w : WienerPath => w T) (coePath ∘ wienerCompactBridge T) W at hInd
  have hM : MeasurableSpace.comap coePath inferInstance =
      (inferInstance : MeasurableSpace C(Iic T, ℝ)) := by
    calc
      _ = ⨆ t : Iic T, (inferInstance : MeasurableSpace ℝ).comap (fun g : C(Iic T,ℝ) => g t) := by
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        rfl
      _ = _ := ContinuousMap.measurableSpace_eq_iSup_comap_eval.symm
  rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp, hM] at hInd
  exact (IndepFun_iff_Indep _ _ _).2 hInd

/-- The exact joint law of the observed endpoint and the original centered
bridge, with the endpoint expressed in physical height coordinates. -/
theorem wienerTerminal_compactBridge_law (T : ℝ≥0) (hT : 0 < T) (x : ℝ) :
    W.map (fun w => (x+w T, wienerCompactBridge T w)) =
      (gaussianReal x T).prod (W.map (wienerCompactBridge T)) := by
  have hEval : Measurable (fun w : WienerPath => w T) := ContinuousMap.measurable_eval _
  have hAdd : Measurable (fun y : ℝ => x+y) := measurable_const.add measurable_id
  have hBridge := measurable_wienerCompactBridge T
  have hInd : IndepFun (fun w : WienerPath => x+w T) (wienerCompactBridge T) W :=
    (indepFun_wienerTerminal_compactBridge T hT).comp hAdd measurable_id
  have hLaw : W.map (fun w : WienerPath => x+w T) = gaussianReal x T := by
    have hTerminal := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.hasLaw_eval T
    rw [show (fun w : WienerPath => x+w T) = (fun y : ℝ => x+y) ∘ (fun w : WienerPath => w T) by rfl,
      ← Measure.map_map hAdd hEval, hTerminal.map_eq]
    simpa using gaussianReal_map_const_add (μ := (0:ℝ)) (v := T) x
  have hEnd : Measurable (fun w : WienerPath => x+w T) := hAdd.comp hEval
  exact (hInd.map_prod_eq_prod_map_map hEnd.aemeasurable hBridge.aemeasurable).trans
    (congrArg (fun ν => ν.prod (W.map (wienerCompactBridge T))) hLaw)

/-- Reattach the physical endpoints to the same centered compact bridge. -/
def bridgeAboveZero (T : ℝ≥0) (x y : ℝ) : Set C(Iic T, ℝ) :=
  {g | ∀ t : Iic T, 0 ≤ x + ((t.val:ℝ)/(T:ℝ))*(y-x) + g t}

private theorem measurableSet_jointBridgeAboveZero (T : ℝ≥0) (x : ℝ) :
    MeasurableSet {p : ℝ × C(Iic T,ℝ) | p.2 ∈ bridgeAboveZero T x p.1} := by
  rw [show {p : ℝ × C(Iic T,ℝ) | p.2 ∈ bridgeAboveZero T x p.1} =
      ⋂ t : Iic T, {p : ℝ × C(Iic T,ℝ) | 0 ≤ x+((t.val:ℝ)/(T:ℝ))*(p.1-x)+p.2 t} by
    ext p; simp [bridgeAboveZero]]
  exact (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet

/-- The actual killed endpoint law is the unconditioned endpoint law
weighted by the probability that its physical Brownian bridge survives. -/
theorem killedWienerEndpoint_eq_bridgeWeight (T : ℝ≥0) (hT : 0 < T) (x : ℝ) :
    killedWienerEndpoint T x =
      (gaussianReal x T).withDensity (fun y =>
        (W.map (wienerCompactBridge T)) (bridgeAboveZero T x y)) := by
  let Ω := C(Iic T,ℝ)
  let ν := W.map (wienerCompactBridge T)
  have hMeasL := measurable_wienerCompactBridge T
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hMeasL.aemeasurable).2 inferInstance
  let S : Set (ℝ × Ω) := {p | p.2 ∈ bridgeAboveZero T x p.1}
  have hS : MeasurableSet S := measurableSet_jointBridgeAboveZero T x
  let F (w : WienerPath) := (x+w T,wienerCompactBridge T w)
  have hF : Measurable F := (measurable_const.add (ContinuousMap.measurable_eval _)).prodMk hMeasL
  have hEvent (w : WienerPath) :
      w ∈ wienerAboveBarrier T x ↔ F w ∈ S := by
    change (∀ t : ℝ≥0, t ≤ T → 0 ≤ x+w t) ↔
      ∀ t : Iic T, 0 ≤ x+((t.val:ℝ)/(T:ℝ))*(x+w T-x) +
        (w t.val-((t.val:ℝ)/(T:ℝ))*w T)
    have hEq (t : Iic T) :
        x+((t.val:ℝ)/(T:ℝ))*(x+w T-x)+(w t.val-((t.val:ℝ)/(T:ℝ))*w T) =
          x+w t.val := by ring
    simp only [hEq]
    exact ⟨fun h t => h t.val t.property, fun h t ht => h ⟨t,ht⟩⟩
  ext U hU
  let test : ℝ → ℝ≥0∞ := U.indicator 1
  have hTest : Measurable test := measurable_one.indicator hU
  let g (p : ℝ × Ω) := S.indicator (fun p => test p.1) p
  have hg : Measurable g := (hTest.comp measurable_fst).indicator hS
  calc
    _ = ∫⁻ w in wienerAboveBarrier T x, test (x+w T) ∂W :=
      (lintegral_indicator_one hU).symm.trans (killedWienerEndpoint_lintegral T x test hTest)
    _ = ∫⁻ w, g (F w) ∂W := by
      rw [← lintegral_indicator (measurableSet_wienerAboveBarrier T x)]
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ wienerAboveBarrier T x
      · simp only [g, indicator_of_mem hw, indicator_of_mem ((hEvent w).mp hw)]
        rfl
      · simp only [g, indicator_of_notMem hw, indicator_of_notMem ((hEvent w).not.mp hw)]
    _ = ∫⁻ p, g p ∂(gaussianReal x T).prod ν := by
      rw [← lintegral_map hg hF]
      exact congrArg (fun m => ∫⁻ p, g p ∂m) (wienerTerminal_compactBridge_law T hT x)
    _ = ∫⁻ y, test y * ν (bridgeAboveZero T x y) ∂gaussianReal x T := by
      rw [lintegral_prod _ hg.aemeasurable]
      apply lintegral_congr
      intro y
      have hSlice : MeasurableSet (bridgeAboveZero T x y) :=
        (measurable_const.prodMk measurable_id) hS
      change (∫⁻ q, (bridgeAboveZero T x y).indicator (fun _ => test y) q ∂ν) = _
      exact lintegral_indicator_const hSlice _
    _ = _ := by
      rw [withDensity_apply _ hU, ← lintegral_indicator hU]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ U
      · simp [test, ν, indicator_of_mem hy]
      · simp [test, indicator_of_notMem hy]

/-- The killed-to-free heat ratio for the literal one-dimensional
Brownian bridge from a nonnegative start. -/
def wienerBridgeSurvivalWeight (T : ℝ≥0) (x : ℝ) : ℝ → ℝ≥0∞ :=
  (Ici 0).indicator fun y => ENNReal.ofReal (1 - Real.exp (-2*x*y/(T:ℝ)))

private theorem measurable_wienerBridgeSurvivalWeight (T : ℝ≥0) (x : ℝ) :
    Measurable (wienerBridgeSurvivalWeight T x) :=
  (show Measurable (fun y : ℝ => ENNReal.ofReal (1-Real.exp (-2*x*y/(T:ℝ)))) from by
    fun_prop).indicator measurableSet_Ici

private theorem killedWienerEndpoint_eq_expWeight (T : ℝ≥0) (hT : 0 < T) (x : ℝ) (hx : 0 ≤ x) :
    killedWienerEndpoint T x = (gaussianReal x T).withDensity (wienerBridgeSurvivalWeight T x) := by
  let f := gaussianPDF x T
  let g (y : ℝ) := ENNReal.ofReal (1-Real.exp (-2*x*y/(T:ℝ)))
  have hf : Measurable f := measurable_gaussianPDF _ _
  have hg : Measurable g := by unfold g; fun_prop
  change killedWienerEndpoint T x = (gaussianReal x T).withDensity ((Ici 0).indicator g)
  rw [killedWienerEndpoint_eq_withDensity T hT x hx, gaussianReal_of_var_ne_zero _ hT.ne',
    withDensity_indicator measurableSet_Ici, restrict_withDensity measurableSet_Ici,
    ← withDensity_mul _ hf hg]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  have hArg : -(y-(-x))^2/(2*(T:ℝ)) =
      -(y-x)^2/(2*(T:ℝ)) + (-2*x*y/(T:ℝ)) := by field_simp; ring
  have hReflect : gaussianPDFReal (-x) T y =
      gaussianPDFReal x T y * Real.exp (-2*x*y/(T:ℝ)) := by
    unfold gaussianPDFReal
    rw [hArg, Real.exp_add]
    ring
  change ENNReal.ofReal (gaussianPDFReal x T y) - ENNReal.ofReal (gaussianPDFReal (-x) T y) =
    ENNReal.ofReal (gaussianPDFReal x T y) * ENNReal.ofReal (1-Real.exp (-2*x*y/(T:ℝ)))
  rw [← ENNReal.ofReal_sub _ (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), hReflect]
  congr 1
  ring

/-- For almost every actual Gaussian terminal height, the ordinary
Borel compact bridge survives with the exact exponential probability. -/
theorem ae_wienerCompactBridge_survival_eq (T : ℝ≥0) (hT : 0 < T) (x : ℝ) (hx : 0 ≤ x) :
    ∀ᵐ y ∂gaussianReal x T,
      (W.map (wienerCompactBridge T)) (bridgeAboveZero T x y) =
        wienerBridgeSurvivalWeight T x y := by
  let ν := W.map (wienerCompactBridge T)
  have hMeasL := measurable_wienerCompactBridge T
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hMeasL.aemeasurable).2 inferInstance
  have hMeas : Measurable (fun y => ν (bridgeAboveZero T x y)) :=
    measurable_measure_prodMk_left (measurableSet_jointBridgeAboveZero T x)
  exact (withDensity_eq_iff_of_sigmaFinite hMeas.aemeasurable
    (measurable_wienerBridgeSurvivalWeight T x).aemeasurable).mp
      ((killedWienerEndpoint_eq_bridgeWeight T hT x).symm.trans
        (killedWienerEndpoint_eq_expWeight T hT x hx))

/-- The same exact bridge survival probability at a prescribed middle
minimum threshold, retaining the two physical endpoint heights. -/
theorem ae_wienerCompactBridge_survival_above (T : ℝ≥0) (hT : 0 < T)
    (x z : ℝ) (hzx : z ≤ x) :
    ∀ᵐ y ∂gaussianReal x T,
      (W.map (wienerCompactBridge T)) {g | ∀ t : Iic T,
        z ≤ x + ((t.val:ℝ)/(T:ℝ))*(y-x) + g t} =
          wienerBridgeSurvivalWeight T (x-z) (y-z) := by
  let shift (y : ℝ) := y-z
  have hShift : Measurable shift := measurable_id.sub measurable_const
  have hEq : shift = fun y => -z+y := by funext y; dsimp [shift]; ring
  have hMap : (gaussianReal x T).map shift = gaussianReal (x-z) T := by
    rw [hEq, gaussianReal_map_const_add, sub_eq_add_neg]
  have h := ae_wienerCompactBridge_survival_eq T hT (x-z) (sub_nonneg.mpr hzx)
  rw [← hMap] at h
  filter_upwards [ae_of_ae_map hShift.aemeasurable h] with y hy
  have hEvent : {g : C(Iic T, ℝ) | ∀ t : Iic T,
      z ≤ x+((t.val:ℝ)/(T:ℝ))*(y-x)+g t} = bridgeAboveZero T (x-z) (y-z) := by
    ext g
    change (∀ t : Iic T, z ≤ x+((t.val:ℝ)/(T:ℝ))*(y-x)+g t) ↔
      ∀ t : Iic T, 0 ≤ x-z+((t.val:ℝ)/(T:ℝ))*(y-z-(x-z))+g t
    simp only [show y-z-(x-z)=y-x by ring]
    constructor
    · intro h t
      linarith only [h t]
    · intro h t
      linarith only [h t]
  rw [hEvent]
  exact hy

/-- The one-dimensional bridge conditioned to stay positive has the
ratio of the exact threshold and zero-barrier probabilities. -/
theorem ae_wienerCompactBridge_positive_survival_above (T : ℝ≥0) (hT : 0 < T)
    (x z : ℝ) (hx : 0 < x) (hz : 0 ≤ z) (hzx : z ≤ x) :
    ∀ᵐ y ∂gaussianReal x T, 0 < y →
      let ν := W.map (wienerCompactBridge T)
      let A := bridgeAboveZero T x y
      let E : Set C(Iic T, ℝ) := {g | ∀ t : Iic T, z ≤ x+((t.val:ℝ)/(T:ℝ))*(y-x)+g t}
      0 < ν A ∧ ((ν A)⁻¹ • ν.restrict A) E =
        (wienerBridgeSurvivalWeight T x y)⁻¹ * wienerBridgeSurvivalWeight T (x-z) (y-z) := by
  filter_upwards [ae_wienerCompactBridge_survival_eq T hT x hx.le,
    ae_wienerCompactBridge_survival_above T hT x z hzx] with y hA hE hy
  let ν := W.map (wienerCompactBridge T)
  let A := bridgeAboveZero T x y
  let E : Set C(Iic T, ℝ) := {g | ∀ t : Iic T, z ≤ x+((t.val:ℝ)/(T:ℝ))*(y-x)+g t}
  change 0 < ν A ∧ ((ν A)⁻¹ • ν.restrict A) E = _
  have hAeq : ν A = wienerBridgeSurvivalWeight T x y := hA
  have hEeq : ν E = wienerBridgeSurvivalWeight T (x-z) (y-z) := hE
  have hEmeas : MeasurableSet E := by
    rw [show E = ⋂ t : Iic T, {g : C(Iic T,ℝ) | z ≤ x+((t.val:ℝ)/(T:ℝ))*(y-x)+g t} by
      ext g; simp [E]]
    exact (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet
  have hSub : E ⊆ A := fun _ hE t => hz.trans (hE t)
  constructor
  · rw [hAeq]
    unfold wienerBridgeSurvivalWeight
    rw [indicator_of_mem (mem_Ici.mpr hy.le), ENNReal.ofReal_pos]
    have hTreal : 0 < (T:ℝ) := by exact_mod_cast hT
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by nlinarith [mul_pos hx hy]) hTreal))
  · rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hEmeas,
      Set.inter_eq_left.mpr hSub, hAeq, hEeq]

end WP.Probability.Wiener
