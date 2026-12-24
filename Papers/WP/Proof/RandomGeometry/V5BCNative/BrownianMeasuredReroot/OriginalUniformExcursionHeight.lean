import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalContourGapTimeConvolution
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootDriftCancel

/-! One actual uniform-time height of the original normalized radial excursion. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private def nonnegativeGap (T : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (contourGapDensity T x)

private theorem measurable_nonnegativeGap_pair :
    Measurable (fun p : ℝ≥0 × ℝ => nonnegativeGap p.1 p.2) := by
  unfold nonnegativeGap contourGapDensity gaussianPDFReal
  fun_prop

private theorem contourGapDensity_pos (T : ℝ≥0) (hT : 0 < T) (x : ℝ) (hx : 0 < x) :
    0 < contourGapDensity T x := by
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  exact mul_pos (div_pos (by positivity) hT') (gaussianPDFReal_pos _ _ _ hT.ne')

private theorem nonnegativeGap_time_convolution {T : ℝ} {a b : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ t in Ioo 0 T, nonnegativeGap t.toNNReal a * nonnegativeGap (T - t).toNNReal b) =
      ENNReal.ofReal (2 * contourGapDensity T.toNNReal (a + b)) := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  let f (t : ℝ) := contourGapDensity t.toNNReal a * contourGapDensity (T - t).toNNReal b
  have htAE := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := T))
  have hpos (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 ≤ f t :=
    mul_nonneg (contourGapDensity_pos _ (Real.toNNReal_pos.2 ht.1) _ ha).le
      (contourGapDensity_pos _ (Real.toNNReal_pos.2 (sub_pos.2 ht.2)) _ hb).le
  have hIntegral := contourGapDensity_time_convolution hT ha hb
  have hInt : Integrable f μ := by
    by_contra hNot
    have hz : (∫ t, f t ∂μ) = 0 := integral_undef hNot
    have hPositive := mul_pos (show (0 : ℝ) < 2 by norm_num)
      (contourGapDensity_pos _ (Real.toNNReal_pos.2 hT) _ (add_pos ha hb))
    rw [← hIntegral] at hPositive
    exact hPositive.ne' hz
  calc
    _ = ∫⁻ t, ENNReal.ofReal (f t) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [htAE] with t ht
      unfold nonnegativeGap f
      exact (ENNReal.ofReal_mul
        (contourGapDensity_pos _ (Real.toNNReal_pos.2 ht.1) _ ha).le).symm
    _ = ENNReal.ofReal (∫ t, f t ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hInt (htAE.mono hpos)).symm
    _ = _ := congrArg ENNReal.ofReal hIntegral

/-- The single actual pinned radial height at physical time s has the product of the original
initial and final contour gap factors, with the exact terminal pinning normalization. -/
theorem original_pinnedRadial_oneAnchor_contourGap_lintegral (s t : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ B, f (wienerCompactPinnedRadius (s + t) B
      ⟨s, mem_Iic.mpr (show s ≤ s + t from le_self_add)⟩) ∂radialWienerCoordinatesLaw) =
    ∫⁻ x in Ioi 0, (radialPinningHeat (s + t) 0)⁻¹ *
      nonnegativeGap s x * nonnegativeGap t x * f x := by
  let v : Iic s := ⟨s, mem_Iic.mpr le_rfl⟩
  let E (g : C(Iic s, ℝ)) := g v
  let K := radialPinningHeat (s + t) 0
  let W (B : RadialWienerCoordinates) := wienerPast s (radialWiener B)
  let B₀ (B : RadialWienerCoordinates) :=
    restrictRadialPrefix s t (wienerCompactPinnedRadius (s + t) B)
  have hE : Measurable E := ContinuousMap.measurable_eval v
  have hB₀ : Measurable B₀ := (continuous_restrictRadialPrefix s t).measurable.comp
    (measurable_wienerCompactPinnedRadius (s + t))
  have hW : Measurable W := (measurable_wienerPast s).comp measurable_radialWiener
  have hHeat : Measurable (fun g : C(Iic s, ℝ) => K⁻¹ * radialPinningHeat t (E g)) :=
    measurable_const.mul ((measurable_radialPinningHeat t).comp hE)
  let H (x : ℝ) := K⁻¹ * radialPinningHeat t x * f x
  have hH : Measurable H := (measurable_const.mul (measurable_radialPinningHeat t)).mul hf
  change (∫⁻ B, f (E (B₀ B)) ∂radialWienerCoordinatesLaw) = _
  have hTest : Measurable (fun g => f (E g)) := hf.comp hE
  rw [← lintegral_map hTest hB₀]
  change (∫⁻ g, f (E g) ∂(radialWienerCoordinatesLaw.map B₀)) = _
  have hLaw := original_pinnedRadial_prefix_law s t hs ht
  change radialWienerCoordinatesLaw.map B₀ =
    (radialWienerCoordinatesLaw.map W).withDensity
      (fun g => K⁻¹ * radialPinningHeat t (E g)) at hLaw
  rw [hLaw, lintegral_withDensity_eq_lintegral_mul _ hHeat hTest]
  change (∫⁻ g, H (E g) ∂radialWienerCoordinatesLaw.map W) = _
  have hHeatTest : Measurable (fun g => H (E g)) := hH.comp hE
  rw [lintegral_map hHeatTest hW]
  change (∫⁻ B, H (radialWiener B s) ∂radialWienerCoordinatesLaw) = _
  have hHeight : Measurable (fun B => radialWiener B s) :=
    (ContinuousMap.measurable_eval s).comp measurable_radialWiener
  rw [← lintegral_map hH hHeight, original_radialWiener_entrance s hs]
  have hStart : Measurable (fun x : ℝ =>
      ENNReal.ofReal (2 * x ^ 2 / (s : ℝ)) * gaussianPDF 0 s x) :=
    (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (2 * x ^ 2 / (s : ℝ)))).mul
      (measurable_gaussianPDF 0 s)
  rw [lintegral_withDensity_eq_lintegral_mul _ hStart hH]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change (ENNReal.ofReal (2 * x ^ 2 / (s : ℝ)) * gaussianPDF 0 s x) *
      (K⁻¹ * radialPinningHeat t x * f x) = _
  rw [radialEntranceDensity_eq_contourGapDensity s x hx]
  change ENNReal.ofReal x * ENNReal.ofReal (contourGapDensity s x) *
      (K⁻¹ * radialPinningHeat t x * f x) =
    K⁻¹ * ENNReal.ofReal (contourGapDensity s x) *
      ENNReal.ofReal (contourGapDensity t x) * f x
  rw [← radialPinningHeat_mul_height_eq_contourGapDensity t x hx]
  ac_rfl

private theorem original_unitExcursion_fixedTime_gap_lintegral {r : ℝ} (hr : r ∈ Ioo 0 1)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ e, f (e r) ∂normalizedExcursionRadialBridgeLaw.toMeasure) =
    ∫⁻ x in Ioi 0, (radialPinningHeat 1 0)⁻¹ *
      nonnegativeGap r.toNNReal x * nonnegativeGap (1 - r).toNNReal x * f x := by
  let s := r.toNNReal
  let t := (1 - r).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.2 hr.1
  have ht : 0 < t := Real.toNNReal_pos.2 (sub_pos.2 hr.2)
  have hTotal : s + t = 1 := by
    apply NNReal.eq
    simp [s, t, Real.coe_toNNReal _ hr.1.le, Real.coe_toNNReal _ (sub_nonneg.2 hr.2.le)]
  have hR : s ≤ 1 := le_of_lt (by
    apply NNReal.coe_lt_coe.mp
    simpa [s, Real.coe_toNNReal _ hr.1.le] using hr.2)
  let v : Iic (1 : ℝ≥0) := ⟨s, mem_Iic.mpr hR⟩
  let E (g : C(Iic (1 : ℝ≥0), ℝ)) := f (g v)
  let R (e : C(ℝ, ℝ)) := e.comp ⟨fun t : Iic (1 : ℝ≥0) => (t.val : ℝ), by fun_prop⟩
  have hE : Measurable E := hf.comp (ContinuousMap.measurable_eval v)
  have hRmap : Measurable R := by
    let : CompactSpace (Iic (1 : ℝ≥0)) := compact_wienerTime 1
    exact ContinuousMap.measurable_iff_eval.mpr fun u => ContinuousMap.measurable_eval _
  have hRval (e : C(ℝ, ℝ)) : E (R e) = f (e r) := by
    change f (e ((s : ℝ))) = f (e r)
    rw [show (s : ℝ) = r from Real.coe_toNNReal _ hr.1.le]
  simp_rw [← hRval]
  rw [← lintegral_map hE hRmap]
  have hLaw := original_wienerCompactPinnedRadius_unit_law
  change radialWienerCoordinatesLaw.map (wienerCompactPinnedRadius 1) =
    normalizedExcursionRadialBridgeLaw.toMeasure.map R at hLaw
  rw [← hLaw, lintegral_map hE (measurable_wienerCompactPinnedRadius 1)]
  have h := original_pinnedRadial_oneAnchor_contourGap_lintegral s t hs ht f hf
  refine Eq.trans (lintegral_congr ?_) (h.trans ?_)
  · intro B
    unfold E
    rw [wienerCompactPinnedRadius_apply, wienerCompactPinnedRadius_apply]
    change f (‖(WithLp.toLp 2 (fun i : Fin 3 => B i s - ((s : ℝ) / (1 : ℝ≥0)) * B i 1) :
      EuclideanSpace ℝ (Fin 3))‖) =
      f (‖(WithLp.toLp 2 (fun i : Fin 3 => B i s - ((s : ℝ) / ((s + t : ℝ≥0) : ℝ)) *
        B i (s + t)) : EuclideanSpace ℝ (Fin 3))‖)
    rw [hTotal]
  · rw [hTotal]

private theorem unitGap_weight_normalization (x : ℝ) :
    (radialPinningHeat 1 0)⁻¹ * ENNReal.ofReal (2 * contourGapDensity 1 (x + x)) =
      ENNReal.ofReal (4 * x * Real.exp (-2 * x ^ 2)) := by
  let c := (2 : ℝ) * gaussianPDFReal 0 1 0
  have hc : 0 < c := mul_pos (by norm_num) (gaussianPDFReal_pos _ _ _ (by norm_num))
  have hHeat : radialPinningHeat 1 0 = ENNReal.ofReal c := by
    simp [radialPinningHeat, c]
  have hExp : -(x + x) ^ 2 / 2 = -2 * x ^ 2 := by ring
  have hFactor : 2 * contourGapDensity 1 (x + x) = c * (4 * x * Real.exp (-2 * x ^ 2)) := by
    dsimp [contourGapDensity, c, gaussianPDFReal]
    simp only [sub_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), neg_zero,
      zero_div, Real.exp_zero, mul_one, div_one]
    rw [hExp]
    ring
  rw [hFactor, ENNReal.ofReal_mul hc.le, ← hHeat, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simpa [hHeat] using hc) (by simp [hHeat]), one_mul]

set_option maxHeartbeats 800000 in
-- The measurable two-variable kernel is elaborated against restricted product measures.
/-- A uniform time of the literal normalized radial excursion has the Rayleigh density
4x exp(-2x²) at every positive height. The time measure is the original unit Lebesgue law. -/
theorem original_normalizedExcursion_uniformHeight_lintegral (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ r in Ioo 0 1, ∫⁻ e, f (e r) ∂normalizedExcursionRadialBridgeLaw.toMeasure) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (4 * x * Real.exp (-2 * x ^ 2)) * f x := by
  let g (r x : ℝ) := (radialPinningHeat 1 0)⁻¹ *
    nonnegativeGap r.toNNReal x * nonnegativeGap (1 - r).toNNReal x * f x
  have hNN : Measurable Real.toNNReal := continuous_real_toNNReal.measurable
  have hTime : Measurable (fun r : ℝ => (1 - r).toNNReal) :=
    hNN.comp (measurable_const.sub measurable_id)
  have hG : Measurable (Function.uncurry g) :=
    ((measurable_const.mul (measurable_nonnegativeGap_pair.comp
      ((hNN.comp measurable_fst).prodMk measurable_snd))).mul
      (measurable_nonnegativeGap_pair.comp ((hTime.comp measurable_fst).prodMk measurable_snd))).mul
      (hf.comp measurable_snd)
  calc
    _ = ∫⁻ r in Ioo 0 1, ∫⁻ x in Ioi 0, g r x := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      exact original_unitExcursion_fixedTime_gap_lintegral hr f hf
    _ = ∫⁻ x in Ioi 0, ∫⁻ r in Ioo 0 1, g r x :=
      lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hInner : Measurable (fun r : ℝ =>
          nonnegativeGap r.toNNReal x * nonnegativeGap (1 - r).toNNReal x) :=
        (measurable_nonnegativeGap_pair.comp (hNN.prodMk measurable_const)).mul
          (measurable_nonnegativeGap_pair.comp (hTime.prodMk measurable_const))
      have hEq (r : ℝ) : g r x = (radialPinningHeat 1 0)⁻¹ *
          (nonnegativeGap r.toNNReal x * nonnegativeGap (1 - r).toNNReal x * f x) := by
        unfold g
        ac_rfl
      simp_rw [hEq]
      have hConst : Measurable (fun r : ℝ =>
          nonnegativeGap r.toNNReal x * nonnegativeGap (1 - r).toNNReal x * f x) :=
        hInner.mul measurable_const
      rw [lintegral_const_mul _ hConst, lintegral_mul_const _ hInner,
        nonnegativeGap_time_convolution (by norm_num : (0 : ℝ) < 1) hx hx,
        Real.toNNReal_one, ← mul_assoc, unitGap_weight_normalization x]

/-- Integrate the physical contour-gap factors over all successive positive subdivisions
of a fixed length. A one-gap contour has its actual factor at the whole duration. -/
def contourGapTimeSimplex (T : ℝ) : List ℝ → ℝ≥0∞
  | [] => 0
  | [d] => nonnegativeGap T.toNNReal d
  | d :: e :: tail => ∫⁻ t in Ioo 0 T,
      nonnegativeGap t.toNNReal d * contourGapTimeSimplex (T - t) (e :: tail)

/-- Integrating the successive positive physical subdivisions leaves the single original
contour-gap factor at the sum of the gaps, with the exact factor two for each internal split. -/
theorem contourGapTimeSimplex_eq (T : ℝ) (hT : 0 < T)
    (gaps : List ℝ) (hne : gaps ≠ []) (hPos : ∀ x ∈ gaps, 0 < x) :
    contourGapTimeSimplex T gaps =
      (2 : ℝ≥0∞) ^ (gaps.length - 1) * nonnegativeGap T.toNNReal gaps.sum := by
  induction gaps generalizing T with
  | nil => exact False.elim (hne rfl)
  | cons d gaps ih =>
    cases gaps with
    | nil => simp [contourGapTimeSimplex]
    | cons e tail =>
      have hd : 0 < d := hPos d (by simp)
      have he : 0 < e := hPos e (by simp)
      have htail (x : ℝ) (hx : x ∈ e :: tail) : 0 < x := hPos x (List.mem_cons_of_mem d hx)
      have hsum : 0 < (e :: tail).sum := by
        rw [List.sum_cons]
        exact add_pos_of_pos_of_nonneg he
          (List.sum_nonneg fun x hx => (htail x (List.mem_cons_of_mem e hx)).le)
      let p : ℝ≥0∞ := 2 ^ tail.length
      let k (r : ℝ) := nonnegativeGap r.toNNReal d *
        nonnegativeGap (T - r).toNNReal (e :: tail).sum
      have hk : Measurable k :=
        (measurable_nonnegativeGap_pair.comp
          (continuous_real_toNNReal.measurable.prodMk measurable_const)).mul
          (measurable_nonnegativeGap_pair.comp
            ((continuous_real_toNNReal.measurable.comp
              (measurable_const.sub measurable_id)).prodMk measurable_const))
      calc
        _ = ∫⁻ r in Ioo 0 T, p * k r := by
          unfold contourGapTimeSimplex
          apply setLIntegral_congr_fun measurableSet_Ioo
          intro r hr
          change nonnegativeGap r.toNNReal d *
            contourGapTimeSimplex (T - r) (e :: tail) = p * k r
          rw [ih (T - r) (sub_pos.mpr hr.2) (List.cons_ne_nil _ _) htail]
          simp only [List.length_cons, Nat.add_sub_cancel, p, k]
          ac_rfl
        _ = p * ENNReal.ofReal (2 * contourGapDensity T.toNNReal (d + (e :: tail).sum)) := by
          rw [lintegral_const_mul _ hk]
          exact congrArg (p * ·) (nonnegativeGap_time_convolution hT hd hsum)
        _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num only [ENNReal.ofReal_ofNat]
          simp only [List.length_cons, Nat.add_sub_cancel, List.sum_cons, pow_succ, nonnegativeGap]
          unfold p
          rw [mul_assoc]

end WP.V5.Brownian.MeasuredReroot
