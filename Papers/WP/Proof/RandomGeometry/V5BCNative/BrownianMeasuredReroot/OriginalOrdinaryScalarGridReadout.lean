import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootGapDensity
import Papers.WP.Proof.Probability.OriginalScalarBridgePathDisintegration
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialFiniteGridLaw

/-! The ordered physical height and minimum readout of an ordinary scalar bridge. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev Path (T : ℝ≥0) := C(Iic T, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure

private def lastTime (T : ℝ≥0) : Iic T := ⟨T, mem_Iic.mpr le_rfl⟩

/-- Sum of the positive physical durations of an ordered nonempty scalar bridge grid. -/
def scalarGridDuration : (n : ℕ) → (Fin (n + 1) → ℝ≥0) → ℝ≥0
  | 0, Δ => Δ 0
  | n + 1, Δ => scalarGridDuration n (fun i => Δ i.castSucc) + Δ (Fin.last (n + 1))

theorem scalarGridDuration_pos (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (hΔ : ∀ i, 0 < Δ i) : 0 < scalarGridDuration n Δ := by
  induction n with
  | zero => exact hΔ 0
  | succ n ih =>
    exact add_pos_of_pos_of_nonneg (ih (fun i => Δ i.castSucc) (fun i => hΔ i.castSucc))
      (Δ (Fin.last (n + 1))).2

/-- The same actual initial vertex and all successive grid heights and compact minima,
read from the original scalar bridge with its first physical duration positive. -/
def readScalarBridgeGrid : (n : ℕ) → (Δ : Fin (n + 1) → ℝ≥0) →
    Path (scalarGridDuration n Δ) → RadialGridData (n + 1)
  | 0, Δ, p =>
    appendRadialGridGap 0
      (firstRadialGridData (p ⟨0, mem_Iic.mpr zero_le⟩), p (lastTime (Δ 0)),
        compactWienerMinimum (Δ 0) p)
  | n + 1, Δ, p =>
    let d : Fin (n + 1) → ℝ≥0 := fun i => Δ i.castSucc
    let s := scalarGridDuration n d
    let t := Δ (Fin.last (n + 1))
    appendRadialGridGap (n + 1)
      (readScalarBridgeGrid n d (restrictRadialPrefix s t p), p (lastTime (s + t)),
        compactWienerMinimum t (compactRadialGap s t p))

private theorem scalarGrid_append_measurable (n : ℕ) :
    Measurable (appendRadialGridGap n) := by
  refine measurable_fst.fst.prodMk ((measurable_pi_iff.mpr ?_).prodMk (measurable_pi_iff.mpr ?_))
  all_goals intro i
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [appendRadialGridGap, Fin.snoc_last] using
        (measurable_snd.fst : Measurable (fun p : RadialGridData n × (ℝ × ℝ) => p.2.1))
    · change Measurable (fun p : RadialGridData n × (ℝ × ℝ) =>
        (@Fin.snoc n (fun _ : Fin (n + 1) => ℝ) p.1.2.1 p.2.1) j.castSucc)
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst.snd.fst
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [appendRadialGridGap, Fin.snoc_last] using
        (measurable_snd.snd : Measurable (fun p : RadialGridData n × (ℝ × ℝ) => p.2.2))
    · change Measurable (fun p : RadialGridData n × (ℝ × ℝ) =>
        (@Fin.snoc n (fun _ : Fin (n + 1) => ℝ) p.1.2.2 p.2.2) j.castSucc)
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst.snd.snd

theorem measurable_readScalarBridgeGrid (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0) :
    Measurable (readScalarBridgeGrid n Δ) := by
  induction n with
  | zero =>
    have hFirst : Measurable firstRadialGridData :=
      measurable_id.prodMk (measurable_const.prodMk measurable_const)
    exact (scalarGrid_append_measurable 0).comp
      ((hFirst.comp (ContinuousMap.measurable_eval _)).prodMk
        ((ContinuousMap.measurable_eval _).prodMk (measurable_compactWienerMinimum _)))
  | succ n ih =>
    let d : Fin (n + 1) → ℝ≥0 := fun i => Δ i.castSucc
    exact (scalarGrid_append_measurable (n + 1)).comp
      (((ih d).comp (continuous_restrictRadialPrefix _ _).measurable).prodMk
        ((ContinuousMap.measurable_eval _).prodMk
          ((measurable_compactWienerMinimum _).comp (measurable_compactRadialGap _ _))))

/-- An actual compact scalar bridge ends at its physical endpoint, for every positive length. -/
theorem ordinaryScalarBridgeMeasure_terminal_ae (T : ℝ≥0) (hT : 0 < T) (x y : ℝ) :
    ∀ᵐ p ∂ordinaryScalarBridgeMeasure T x y, p (lastTime T) = y := by
  let attach (g : Path T) := attachScalarBridgeEndpoints T x (y, g)
  have hAttach : Measurable attach :=
    (measurable_attachScalarBridgeEndpoints T x).comp measurable_prodMk_left
  have hEval : Measurable (fun p : Path T => p (lastTime T)) := ContinuousMap.measurable_eval _
  change ∀ᵐ p ∂(W.map (wienerCompactBridge T)).map attach, p (lastTime T) = y
  refine (ae_map_iff hAttach.aemeasurable (measurableSet_eq_fun hEval measurable_const)).2 ?_
  have hAttachEval : Measurable (fun g : Path T => attach g (lastTime T)) := hEval.comp hAttach
  refine (ae_map_iff (measurable_wienerCompactBridge T).aemeasurable
    (measurableSet_eq_fun hAttachEval measurable_const)).2 ?_
  filter_upwards with w
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  change x + ((T : ℝ) / (T : ℝ)) * (y - x) + (w T - ((T : ℝ) / (T : ℝ)) * w T) = y
  rw [div_self hT', one_mul, one_mul, sub_self, add_zero, add_sub_cancel]

/-- A finite actual scalar grid can be split at the last interior anchor. The law uses the
true seam Gaussian and both independent original bridge restrictions before reading minima. -/
theorem ordinaryScalarBridgeGrid_lastSplit_lintegral (n : ℕ) (Δ : Fin (n + 2) → ℝ≥0)
    (hΔ : ∀ i, 0 < Δ i) (x y : ℝ) (F : RadialGridData (n + 2) → ℝ≥0∞)
    (hF : Measurable F) :
    let d : Fin (n + 1) → ℝ≥0 := fun i => Δ i.castSucc
    let s := scalarGridDuration n d
    let t := Δ (Fin.last (n + 1))
    (∫⁻ p, F (readScalarBridgeGrid (n + 1) Δ p) ∂ordinaryScalarBridgeMeasure (s + t) x y) =
      ∫⁻ z, ∫⁻ g, ∫⁻ h, F (appendRadialGridGap (n + 1)
        (readScalarBridgeGrid n d g, y, compactWienerMinimum t h))
        ∂ordinaryScalarBridgeMeasure t z y ∂ordinaryScalarBridgeMeasure s x z
        ∂gaussianReal (ordinaryScalarBridgeSeamMean s t x y) (s * t / (s + t)) := by
  intro d s t
  have hs : 0 < s := scalarGridDuration_pos n d fun i => hΔ i.castSucc
  have ht : 0 < t := hΔ (Fin.last (n + 1))
  let G (p : ℝ × Path s × Path t) := F (appendRadialGridGap (n + 1)
    (readScalarBridgeGrid n d p.2.1, y, compactWienerMinimum t p.2.2))
  have hG : Measurable G := hF.comp ((scalarGrid_append_measurable (n + 1)).comp
    (((measurable_readScalarBridgeGrid n d).comp measurable_snd.fst).prodMk
      (measurable_const.prodMk ((measurable_compactWienerMinimum t).comp measurable_snd.snd))))
  refine Eq.trans (lintegral_congr_ae ?_)
    (ordinaryScalarBridgePathSplit_lintegral s t hs ht x y G hG)
  filter_upwards [ordinaryScalarBridgeMeasure_terminal_ae (s + t) (add_pos hs ht) x y] with p hp
  change F (appendRadialGridGap (n + 1) (readScalarBridgeGrid n d (restrictRadialPrefix s t p),
    p (lastTime (s + t)), compactWienerMinimum t (compactRadialGap s t p))) =
    F (appendRadialGridGap (n + 1) (readScalarBridgeGrid n d (restrictRadialPrefix s t p),
      y, compactWienerMinimum t (compactRadialGap s t p)))
  rw [hp]


/-- An actual compact scalar bridge starts at its left endpoint almost surely. -/
theorem ordinaryScalarBridgeMeasure_initial_ae (T : ℝ≥0) (x y : ℝ) :
    ∀ᵐ p ∂ordinaryScalarBridgeMeasure T x y, p ⟨0, mem_Iic.mpr zero_le⟩ = x := by
  let attach (g : Path T) := attachScalarBridgeEndpoints T x (y, g)
  let first : Iic T := ⟨0, mem_Iic.mpr zero_le⟩
  have hAttach : Measurable attach :=
    (measurable_attachScalarBridgeEndpoints T x).comp measurable_prodMk_left
  have hEval : Measurable (fun p : Path T => p first) := ContinuousMap.measurable_eval _
  change ∀ᵐ p ∂(W.map (wienerCompactBridge T)).map attach, p first = x
  refine (ae_map_iff hAttach.aemeasurable (measurableSet_eq_fun hEval measurable_const)).2 ?_
  have hAttachEval : Measurable (fun g : Path T => attach g first) := hEval.comp hAttach
  refine (ae_map_iff (measurable_wienerCompactBridge T).aemeasurable
    (measurableSet_eq_fun hAttachEval measurable_const)).2 ?_
  have hZero : ∀ᵐ w ∂W, w 0 = 0 := by
    have h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.hasLaw_eval 0
    rw [gaussianReal_zero_var] at h
    exact h.ae_eq_of_dirac
  filter_upwards [hZero] with w hw
  change x + (0 / (T : ℝ)) * (y - x) + (w 0 - (0 / (T : ℝ)) * w T) = x
  simp [hw]

private def scalarGapFactor (T : ℝ≥0) (x y m : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (contourGapDensity T (x + y - 2 * m))

private theorem measurable_scalarGapFactor (T : ℝ≥0) (x y : ℝ) :
    Measurable (scalarGapFactor T x y) := by
  unfold scalarGapFactor contourGapDensity gaussianPDFReal
  fun_prop

/-- Integrate the last physical minimum with its own exact contour gap density, preserving
all the preceding signed grid heights and minima. -/
def scalarGridLastGap (n : ℕ) (T : ℝ≥0) (x y : ℝ)
    (F : RadialGridData (n + 1) → ℝ≥0∞) (p : RadialGridData n) : ℝ≥0∞ :=
  ∫⁻ m in Iio (min x y), scalarGapFactor T x y m * F (appendRadialGridGap n (p, y, m))

private theorem measurable_scalarGridLastGap (n : ℕ) (T : ℝ≥0) (x y : ℝ)
    (F : RadialGridData (n + 1) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (scalarGridLastGap n T x y F) := by
  let B (p : RadialGridData n × ℝ) := scalarGapFactor T x y p.2 *
    F (appendRadialGridGap n (p.1, y, p.2))
  have hB : Measurable B := ((measurable_scalarGapFactor T x y).comp measurable_snd).mul
    (hF.comp ((scalarGrid_append_measurable n).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))
  exact hB.lintegral_prod_right'

/-- Iterated actual scalar gap density in the full ordered physical grid. Heights are
integrated at each interior seam and every true minimum is below both of its own endpoints. -/
def scalarBridgeGridDensity : (n : ℕ) → (Fin (n + 1) → ℝ≥0) → ℝ → ℝ →
    (RadialGridData (n + 1) → ℝ≥0∞) → ℝ≥0∞
  | 0, Δ, x, y, F => scalarGridLastGap 0 (Δ 0) x y F (firstRadialGridData x)
  | n + 1, Δ, x, y, F =>
    ∫⁻ z, scalarBridgeGridDensity n (fun i => Δ i.castSucc) x z
      (scalarGridLastGap (n + 1) (Δ (Fin.last (n + 1))) z y F)

private theorem original_scalarGridLastGap_lintegral (n : ℕ) (T : ℝ≥0) (hT : 0 < T)
    (x y : ℝ) (F : RadialGridData (n + 1) → ℝ≥0∞) (hF : Measurable F)
    (p : RadialGridData n) :
    gaussianPDF x T y * (∫⁻ g,
      F (appendRadialGridGap n (p, y, compactWienerMinimum T g))
        ∂ordinaryScalarBridgeMeasure T x y) = scalarGridLastGap n T x y F p := by
  let f (m : ℝ) := F (appendRadialGridGap n (p, y, m))
  change gaussianPDF x T y * (∫⁻ g, f (compactWienerMinimum T g)
    ∂ordinaryScalarBridgeMeasure T x y) = _
  have hf : Measurable f := hF.comp ((scalarGrid_append_measurable n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  rw [← lintegral_map hf (measurable_compactWienerMinimum T),
    ← smul_eq_mul, ← lintegral_smul_measure,
    ordinaryScalarBridgeMinimum_gaussianGapDensity T hT x y]
  have hD : Measurable (fun m => ENNReal.ofReal (contourGapDensity T (x + y - 2 * m))) :=
    measurable_scalarGapFactor T x y
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hf]
  rfl

private theorem original_scalarBridgeWeightedSeam (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (x y : ℝ) (F : ℝ → ℝ≥0∞) :
    gaussianPDF x (s + t) y *
      (∫⁻ z, F z ∂gaussianReal (ordinaryScalarBridgeSeamMean s t x y) (s * t / (s + t))) =
      ∫⁻ z, gaussianPDF x s z * (gaussianPDF z t y * F z) := by
  let k := s * t / (s + t)
  let m := ordinaryScalarBridgeSeamMean s t x y
  have hk : 0 < k := by dsimp only [k]; positivity
  have hG (u : ℝ) (T : ℝ≥0) (v : ℝ) : gaussianPDF u T v ≠ ∞ := ENNReal.ofReal_ne_top
  have hGM : Measurable (gaussianPDF m k) := measurable_gaussianPDF m k
  change gaussianPDF x (s + t) y * (∫⁻ z, F z ∂gaussianReal m k) = _
  rw [gaussianReal_of_var_ne_zero m hk.ne',
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hGM
      (Filter.Eventually.of_forall fun z => lt_top_iff_ne_top.2 (hG m k z)) _,
    ← lintegral_const_mul' _ _ (hG x (s + t) y)]
  apply lintegral_congr
  intro z
  have hPDF : gaussianPDF x (s + t) y * gaussianPDF m k z =
      gaussianPDF x s z * gaussianPDF z t y := by
    unfold gaussianPDF
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      originalScalarBridge_seam_gaussianDensity s t hs ht x y z]
  change gaussianPDF x (s + t) y * (gaussianPDF m k z * F z) = _
  rw [← mul_assoc, hPDF, mul_assoc]

set_option maxHeartbeats 1200000 in
-- Both dependent grid sizes are retained during the product integral induction.
/-- On every positive physical grid of an original ordinary scalar bridge, the endpoint
Gaussian density times the complete height/minimum law is the exact signed gap density. -/
theorem original_ordinaryScalarBridge_finiteGrid_lintegral (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (hΔ : ∀ i, 0 < Δ i) (x y : ℝ) (F : RadialGridData (n + 1) → ℝ≥0∞) (hF : Measurable F) :
    gaussianPDF x (scalarGridDuration n Δ) y *
      (∫⁻ p, F (readScalarBridgeGrid n Δ p)
        ∂ordinaryScalarBridgeMeasure (scalarGridDuration n Δ) x y) =
      scalarBridgeGridDensity n Δ x y F := by
  induction n generalizing x y with
  | zero =>
    let T := Δ 0
    let p₀ := firstRadialGridData x
    have hT : 0 < T := hΔ 0
    change gaussianPDF x T y *
        (∫⁻ p, F (readScalarBridgeGrid 0 Δ p) ∂ordinaryScalarBridgeMeasure T x y) =
      scalarGridLastGap 0 T x y F p₀
    refine Eq.trans (congrArg (gaussianPDF x T y * ·) (lintegral_congr_ae ?_))
      (original_scalarGridLastGap_lintegral 0 T hT x y F hF p₀)
    filter_upwards [ordinaryScalarBridgeMeasure_initial_ae T x y,
      ordinaryScalarBridgeMeasure_terminal_ae T hT x y] with p hi hl
    change F (appendRadialGridGap 0
      (firstRadialGridData (p ⟨0, mem_Iic.mpr zero_le⟩), p (lastTime T),
        compactWienerMinimum T p)) =
      F (appendRadialGridGap 0 (p₀, y, compactWienerMinimum T p))
    rw [hi, hl]
  | succ n ih =>
    let d : Fin (n + 1) → ℝ≥0 := fun i => Δ i.castSucc
    let s := scalarGridDuration n d
    let t := Δ (Fin.last (n + 1))
    have hd : ∀ i, 0 < d i := fun i => hΔ i.castSucc
    have hs : 0 < s := scalarGridDuration_pos n d hd
    have ht : 0 < t := hΔ (Fin.last (n + 1))
    let G (z : ℝ) (g : Path s) (h : Path t) :=
      F (appendRadialGridGap (n + 1) (readScalarBridgeGrid n d g, y, compactWienerMinimum t h))
    let f (z : ℝ) := ∫⁻ g, ∫⁻ h, G z g h
      ∂ordinaryScalarBridgeMeasure t z y ∂ordinaryScalarBridgeMeasure s x z
    change gaussianPDF x (s + t) y *
      (∫⁻ p, F (readScalarBridgeGrid (n + 1) Δ p) ∂ordinaryScalarBridgeMeasure (s + t) x y) =
        ∫⁻ z, scalarBridgeGridDensity n d x z (scalarGridLastGap (n + 1) t z y F)
    rw [ordinaryScalarBridgeGrid_lastSplit_lintegral n Δ hΔ x y F hF]
    change gaussianPDF x (s + t) y *
        (∫⁻ z, f z ∂gaussianReal (ordinaryScalarBridgeSeamMean s t x y) (s * t / (s + t))) = _
    rw [original_scalarBridgeWeightedSeam s t hs ht x y f]
    apply lintegral_congr
    intro z
    let test := scalarGridLastGap (n + 1) t z y F
    have hTest : Measurable test := measurable_scalarGridLastGap (n + 1) t z y F hF
    have hRight := original_scalarGridLastGap_lintegral (n + 1) t ht z y F hF
    have hFinite : gaussianPDF z t y ≠ ∞ := ENNReal.ofReal_ne_top
    change gaussianPDF x s z *
      (gaussianPDF z t y * (∫⁻ g, ∫⁻ h, G z g h
        ∂ordinaryScalarBridgeMeasure t z y ∂ordinaryScalarBridgeMeasure s x z)) = _
    rw [← lintegral_const_mul' _ _ hFinite]
    have hEq : (∫⁻ g, gaussianPDF z t y * (∫⁻ h, G z g h ∂ordinaryScalarBridgeMeasure t z y)
        ∂ordinaryScalarBridgeMeasure s x z) =
          ∫⁻ g, test (readScalarBridgeGrid n d g) ∂ordinaryScalarBridgeMeasure s x z := by
      apply lintegral_congr
      intro g
      exact hRight (readScalarBridgeGrid n d g)
    rw [hEq]
    exact ih d hd x z test hTest

end WP.V5.Brownian.MeasuredReroot
