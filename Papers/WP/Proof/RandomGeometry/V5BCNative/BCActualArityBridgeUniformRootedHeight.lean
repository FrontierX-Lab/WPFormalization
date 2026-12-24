import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeUniformMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalWienerMinimumUniformExcursionHeight

/-! The original minimum-rooted arity bridge observed at an independent uniform time. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.MeasuredReroot

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Path := C(Time, ℝ)
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure
private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The standard-deviation scale of the original projected arity law. -/
def arityScale : ℝ := Real.sqrt (actualBCMarkedProjectionVariance (1, 0))

private theorem arityScale_pos : 0 < arityScale :=
  Real.sqrt_pos_of_pos (actualBCMarkedProjectionVariance_pos (1, 0) (Or.inl one_ne_zero))

private def timeEmbed (u : Iic (1 : ℝ≥0)) : Time :=
  ⟨(u.val : ℝ), u.val.2, by exact_mod_cast u.2⟩

private def timeRead (t : Time) : Iic (1 : ℝ≥0) :=
  ⟨(t.val).toNNReal, mem_Iic.mpr (by
    apply NNReal.coe_le_coe.mp
    simpa [Real.coe_toNNReal _ t.2.1] using t.2.2)⟩

private theorem timeRead_timeEmbed (u : Iic (1 : ℝ≥0)) : timeRead (timeEmbed u) = u :=
  Subtype.ext Real.toNNReal_coe

private theorem arityWiener_periodic_eval (w : WienerPath) (hw : w 0 = 0) (t : Time) :
    actualArityBridgePeriodic (actualMarkedBridgeWiener 0 w) ((t.val : ℝ) : Circle) =
      arityScale * wienerCompactBridge 1 w (timeRead t) := by
  rw [actualArityBridgePeriodic_apply]
  have h0 : actualMarkedBridgeWiener 0 w ⟨0, le_rfl, zero_le_one⟩ = 0 := by
    change arityScale * (w ((0 : ℝ).toNNReal) - 0 * w 1) + 0 * 0 = 0
    simp [hw]
  have h1 : actualMarkedBridgeWiener 0 w ⟨1, zero_le_one, le_rfl⟩ = 0 := by
    change arityScale * (w ((1 : ℝ).toNNReal) - 1 * w 1) + 1 * 0 = 0
    simp
  change actualMarkedBridgeWiener 0 w t -
      ((1 - (t : ℝ)) * actualMarkedBridgeWiener 0 w ⟨0, le_rfl, zero_le_one⟩ +
        (t : ℝ) * actualMarkedBridgeWiener 0 w ⟨1, zero_le_one, le_rfl⟩) = _
  rw [h0, h1, mul_zero, mul_zero, add_zero, sub_zero]
  change arityScale * (w t.val.toNNReal - t.val * w 1) + t.val * 0 =
    arityScale * (w t.val.toNNReal - ((t.val.toNNReal : ℝ) / (1 : ℝ≥0)) * w 1)
  simp [Real.coe_toNNReal _ t.2.1]

private theorem arityWiener_periodic_minimum (w : WienerPath) (hw : w 0 = 0) :
    let x := actualMarkedBridgeWiener 0 w
    actualArityBridgePeriodic x (actualArityBridgeCircularMinimum x) =
      arityScale * compactWienerMinimum 1 (wienerCompactBridge 1 w) := by
  intro x
  let a := actualArityBridgeCircularMinimum x
  let m := actualArityBridgePeriodic x a
  have hmin u : m ≤ actualArityBridgePeriodic x u :=
    actualArityBridgeCircularMinimum_minimizes x u
  change m = arityScale * compactWienerMinimum 1 (wienerCompactBridge 1 w)
  apply le_antisymm
  · rw [mul_comm, ← div_le_iff₀ arityScale_pos, le_compactWienerMinimum]
    intro u
    rw [div_le_iff₀ arityScale_pos, mul_comm]
    have h := hmin (((timeEmbed u : Time).val : ℝ) : Circle)
    rw [arityWiener_periodic_eval w hw, timeRead_timeEmbed] at h
    exact h
  · let r := AddCircle.equivIco (1 : ℝ) 0 a
    let u : Time := ⟨(r : ℝ), r.2.1, by simpa only [zero_add] using r.2.2.le⟩
    have hu : ((u.val : ℝ) : Circle) = a := by
      change ((r.val : ℝ) : Circle) = a
      exact AddCircle.coe_equivIco
    unfold m
    rw [← hu, arityWiener_periodic_eval w hw]
    exact mul_le_mul_of_nonneg_left
      ((le_compactWienerMinimum 1 (wienerCompactBridge 1 w) _).mp le_rfl (timeRead u))
      arityScale_pos.le

/-- Rotate the original path to its earliest circular minimum. -/
def shiftedAtMinimum (x : Path) : Path :=
  actualArityBridgeCircularRotation x (actualArityBridgeCircularMinimum x)

/-- Observe the rooted path at the inverse of the recorded independent circle time. -/
def observeRootedAt (p : Circle × Path) : ℝ :=
  actualArityBridgePeriodic p.2 (-p.1)

private theorem measurable_observeRootedAt : Measurable observeRootedAt :=
  (continuous_eval.comp
    ((continuous_actualArityBridgePeriodic.comp continuous_snd).prodMk
      continuous_fst.neg)).measurable

private theorem observeRootedAt_originalMinimum (x : Path) :
    observeRootedAt (actualArityBridgeCircularMinimum x, shiftedAtMinimum x) =
      -actualArityBridgePeriodic x (actualArityBridgeCircularMinimum x) := by
  let u := actualArityBridgeCircularMinimum x
  let v := AddCircle.equivIco (1 : ℝ) 0 (-u)
  let t : Time := ⟨(v : ℝ), v.2.1, by simpa only [zero_add] using v.2.2.le⟩
  have hq : ((t.val : ℝ) : Circle) = -u := by
    change ((v.val : ℝ) : Circle) = -u
    exact AddCircle.coe_equivIco
  let z₀ : Time := ⟨0, le_rfl, zero_le_one⟩
  let z₁ : Time := ⟨1, zero_le_one, le_rfl⟩
  have hp₀ : actualArityBridgeCircularRotation x u z₀ = 0 :=
    (actualArityBridgeCircularRotation_endpoints x u).1
  have hp₁ : actualArityBridgeCircularRotation x u z₁ = 0 :=
    (actualArityBridgeCircularRotation_endpoints x u).2
  change actualArityBridgePeriodic (actualArityBridgeCircularRotation x u) (-u) = _
  rw [← hq, actualArityBridgePeriodic_apply]
  change actualArityBridgeCircularRotation x u t -
    ((1 - (t : ℝ)) * actualArityBridgeCircularRotation x u z₀ +
      (t : ℝ) * actualArityBridgeCircularRotation x u z₁) = _
  rw [hp₀, hp₁, mul_zero, mul_zero, add_zero, sub_zero]
  change actualArityBridgePeriodic x (u + ((t : ℝ) : Circle)) - actualArityBridgePeriodic x u = _
  rw [hq, add_neg_cancel]
  have h0 : actualArityBridgePeriodic x (0 : Circle) = 0 := by
    let o : Time := ⟨0, le_rfl, zero_le_one⟩
    rw [← AddCircle.coe_zero, show ((0 : ℝ) : Circle) = ((o.val : ℝ) : Circle) from rfl,
      actualArityBridgePeriodic_apply]
    change x o - ((1 - 0) * x o + 0 * x z₁) = 0
    simp
  rw [h0, zero_sub]

/-- At an independent Haar time, the actual minimum-rooted arity bridge has precisely the
uniform height of the original normalized excursion, with the original arity scale. -/
theorem actual_minimumRootedArityBridge_uniformHeight_lintegral
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (observeRootedAt p) ∂
      ((AddCircle.haarAddCircle : Measure Circle).prod
        ((actualMarkedBridgeWienerLaw 0 : Measure Path).map shiftedAtMinimum))) =
      ∫⁻ r in Ioo 0 1, ∫⁻ e, f (arityScale * e r)
        ∂normalizedExcursionRadialBridgeLaw.toMeasure := by
  let h (x : ℝ) := f (arityScale * x)
  have hh : Measurable h := hf.comp (measurable_const.mul measurable_id)
  rw [← original_wienerBridge_depth_eq_uniformExcursionHeight_lintegral h hh]
  let R (x : Path) := (actualArityBridgeCircularMinimum x, shiftedAtMinimum x)
  have hR : Measurable R :=
    measurable_actualArityBridgeCircularMinimum.prodMk
      (continuous_actualArityBridgeCircularRotation.measurable.comp
        (measurable_id.prodMk measurable_actualArityBridgeCircularMinimum))
  have hLaw := actualMarkedBridgeWienerLaw_minimum_and_rotation_product
  change (actualMarkedBridgeWienerLaw 0 : Measure Path).map R =
    (AddCircle.haarAddCircle : Measure Circle).prod
      ((actualMarkedBridgeWienerLaw 0 : Measure Path).map shiftedAtMinimum) at hLaw
  rw [← hLaw]
  have hEval : Measurable (fun p => f (observeRootedAt p)) := hf.comp measurable_observeRootedAt
  rw [lintegral_map hEval hR]
  have hRead : Measurable (fun x => f (observeRootedAt (R x))) := hEval.comp hR
  change (∫⁻ x, f (observeRootedAt (R x)) ∂W.map (actualMarkedBridgeWiener 0)) = _
  rw [lintegral_map hRead (measurable_actualMarkedBridgeWiener 0)]
  let M := compactWienerMinimum (1 : ℝ≥0)
  have hM : Measurable M := measurable_compactWienerMinimum _
  have hTest : Measurable (fun a : ℝ => h (-a)) := hh.comp measurable_neg
  have hAttach : Measurable (fun p : C(Iic (1 : ℝ≥0), ℝ) =>
      attachScalarBridgeEndpoints 1 0 (0, p)) :=
    (measurable_attachScalarBridgeEndpoints 1 0).comp measurable_prodMk_left
  unfold ordinaryScalarBridgeMeasure
  rw [lintegral_map hTest hM, lintegral_map (show Measurable (fun p => h (-M p)) from hTest.comp hM)
    hAttach]
  have hReattach : (fun p : C(Iic (1 : ℝ≥0), ℝ) =>
      attachScalarBridgeEndpoints 1 0 (0, p)) = id := by
    funext p
    ext t
    change 0 + ((t.val : ℝ) / (1 : ℝ≥0)) * (0 - 0) + p t = p t
    simp
  have hReattach_apply (p : C(Iic (1 : ℝ≥0), ℝ)) :
      attachScalarBridgeEndpoints 1 0 (0, p) = p := congrFun hReattach p
  simp_rw [hReattach_apply]
  rw [lintegral_map (show Measurable (fun p => h (-M p)) from hTest.comp hM)
    (measurable_wienerCompactBridge 1)]
  have hZero : ∀ᵐ w ∂W, w 0 = 0 := by
    have hd := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.hasLaw_eval 0
    rw [gaussianReal_zero_var] at hd
    exact hd.ae_eq_of_dirac
  apply lintegral_congr_ae
  filter_upwards [hZero] with w hw
  rw [show R (actualMarkedBridgeWiener 0 w) = _ from rfl, observeRootedAt_originalMinimum,
    arityWiener_periodic_minimum w hw]
  dsimp [h, M]
  rw [mul_neg]

end WP.V5.Brownian.BC.OrdinaryOffspring
