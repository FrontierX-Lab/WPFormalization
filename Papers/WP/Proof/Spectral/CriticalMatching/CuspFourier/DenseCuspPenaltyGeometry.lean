import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspCutoffGeometry
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.ElementaryOriginalDomain
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainRegularSlices
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenArcLengthMeasure
import Papers.WP.Proof.Geometry.JointCarrierFlux.MobiusSpeed
import Papers.WP.Proof.Geometry.HorizontalDeckPowers

/-! The elementary domain and peripheral perimeter terms of Appendix R on
the original compact cusp core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

namespace WP.V5.Stage1.DenseCuspZero

open Set MeasureTheory WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local.ConformalWitness.AnchoredHull WP.V5.Stage1.CyclicMetric WP.V5.Stage1.JointCarrierFlux
open scoped UpperHalfPlane MatrixGroups ENNReal Interval

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- In the elementary case, the monodromy of the original domain is
cyclic even when the ambient surface group is not. Its actual area is
bounded by its original metric perimeter. -/
theorem original_core_elementary_domain_area_le_perimeter
    (D : Set (OrbitSurface Γ)) (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ D)
    (hD : IsOpen D) (hConn : IsConnected D) (hK : IsCompact (closure D))
    (hSmooth : HasNativeSmoothBoundary Γ D) (hCyclic : IsCyclic (componentGroup Γ D x)) :
    OrbitSurface.area Γ D ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier D) := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    (hD.isConnected_iff_isPathConnected.mp hConn)
  exact actual_original_elementary_area_le_frontier Γ D x hD hx
    (actual_smooth_domain_preconnected_boundary_slices Γ D hSmooth)
    ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
    (actual_smooth_domain_upstairs_frontier_locally_finite Γ D hSmooth) hCyclic

private theorem framed_core_peripheral_loop_penalty
    (β : ℝ) (hβ : 0 < β) (P : SL(2, ℝ)) (a : Γ) (s : ℝ) (hs : s ≠ 0)
    (hFrame : inFrame P (a : SL(2, ℝ)) = unipotent s ∨
      inFrame P (a : SL(2, ℝ)) = -unipotent s)
    (γ : ℝ → ℍ) (v : ℝ → ℂ)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasStrictDerivAt (fun r => (γ r : ℂ)) (v t) t)
    (hV : ContinuousOn v (Icc (0 : ℝ) 1))
    (hReg : ∀ t ∈ Ioo (0 : ℝ) 1, v t ≠ 0)
    (hInj : InjOn (OrbitSurface.projection Γ ∘ γ) (Ioo (0 : ℝ) 1))
    (hEnd : γ 1 = (a : SL(2, ℝ)) • γ 0)
    (hCore : ∀ t ∈ Icc (0 : ℝ) 1,
      OrbitSurface.projection Γ (γ t) ∈ deepParabolicTruncation Γ (circumferenceDepth β)) :
    ENNReal.ofReal β ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
      ((OrbitSurface.projection Γ ∘ γ) '' Ioo (0 : ℝ) 1) := by
  let J := Icc (0 : ℝ) 1
  let L := Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹
  let ξ (t : ℝ) := (P⁻¹ • γ t).re
  let w (t : ℝ) := UpperHalfPlane.smulFDeriv L (γ t : ℂ) (v t)
  let speed (t : ℝ) := ‖v t‖ / (γ t).im
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hsPos : 0 < |s| := abs_pos.mpr hs
  have hDet : 0 < L.det.val := by simp [L]
  have hDiff : ξ 1 - ξ 0 = s := by
    have h := congrArg Prod.fst (cuspCoordinates_smul P (a : SL(2, ℝ)) s hFrame (γ 0))
    rw [← hEnd] at h
    change ξ 1 = ξ 0 + s at h
    linarith only [h]
  have ha : a ≠ 1 := by
    intro ha
    have h := hEnd
    rw [ha, Subgroup.coe_one, one_smul] at h
    have he : ξ 1 = ξ 0 := congrArg (fun z : ℍ => (P⁻¹ • z).re) h
    exact hs (by linarith only [hDiff, he])
  have hTrace : |Matrix.trace (a : SL(2, ℝ)).val| = 2 := by
    rw [← trace_inFrame P (a : SL(2, ℝ))]
    exact signed_unipotent_abs_trace _ s hFrame
  have hHeight (t : ℝ) (ht : t ∈ J) : (P⁻¹ • γ t).im ≤ |s| / β := by
    have hn : γ t ∉ displacementRegion (a : SL(2, ℝ)) (circumferenceDepth β) := by
      intro hz
      exact hCore t ht ⟨γ t, rfl, a, ha, hTrace, hz⟩
    have hn' := not_congr (displacementRegion_coordinate_height P (a : SL(2, ℝ)) s hFrame hs
      (circumferenceDepth β) (depth_pos hβ) (γ t))
    have hLog : Real.log (|s| / β) < Real.log (P⁻¹ • γ t).im → False := by
      intro hh
      apply hn'.mp hn
      change Real.log (|s| / (2 * Real.sinh (circumferenceDepth β))) < Real.log (P⁻¹ • γ t).im
      simpa only [circumferenceDepth, Real.sinh_arsinh,
        show 2 * (β / 2) = β from by ring] using hh
    exact le_of_not_gt (fun hh => hLog (Real.log_lt_log (div_pos hsPos hβ) hh))
  have hC : ContinuousOn γ J := fun t ht => ContinuousAt.continuousWithinAt
    (UpperHalfPlane.isEmbedding_coe.continuousAt_iff.mpr (hγ t ht).hasStrictFDerivAt.continuousAt)
  have hSpeed : ContinuousOn speed J := hV.norm.div
    (UpperHalfPlane.continuous_im.comp_continuousOn hC) fun t _ => (γ t).im_ne_zero
  have hW : ContinuousOn w J := by
    have hCoe : ContinuousOn (fun t => (γ t : ℂ)) J :=
      UpperHalfPlane.continuous_coe.comp_continuousOn hC
    have hDen : ContinuousOn (fun t => UpperHalfPlane.denom L (γ t : ℂ)) J := by
      unfold UpperHalfPlane.denom
      exact (continuousOn_const.mul hCoe).add continuousOn_const
    have hCof : ContinuousOn (fun t => (L.det.val : ℂ) / UpperHalfPlane.denom L (γ t : ℂ) ^ 2) J :=
      continuousOn_const.div (hDen.pow 2) fun t _ => pow_ne_zero _ (UpperHalfPlane.denom_ne_zero L (γ t))
    have hDet' : 0 < L.val.det := hDet
    have he : w = fun t => ((L.det.val : ℂ) / UpperHalfPlane.denom L (γ t : ℂ) ^ 2) * v t := by
      funext t
      simp [w, UpperHalfPlane.smulFDeriv, UpperHalfPlane.σ, hDet', mul_comm]
    rw [he]
    exact hCof.mul hV
  have hDeriv (t : ℝ) (ht : t ∈ J) : HasDerivAt ξ (w t).re t := by
    have hd := (UpperHalfPlane.hasStrictFDerivAt_smul L (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ t ht).hasDerivAt
    simp only [Function.comp_def, UpperHalfPlane.ofComplex_apply] at hd
    have hd' : HasDerivAt (fun r => ((P⁻¹ • γ r : ℍ) : ℂ)) (w t) t := by
      convert hd using 1
      rfl
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd'
  have hD : ContinuousOn (fun t => (w t).re) J := Complex.continuous_re.comp_continuousOn hW
  have hFTC : (∫ t in (0 : ℝ)..1, (w t).re) = s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hDeriv t (by
      simpa only [uIcc_of_le h01] using ht)) (hD.intervalIntegrable_of_Icc h01)]
    exact hDiff
  have hPoint (t : ℝ) (ht : t ∈ J) : β / |s| * |(w t).re| ≤ speed t := by
    have hPos := (P⁻¹ • γ t).im_pos
    have hRec : β / |s| ≤ 1 / (P⁻¹ • γ t).im := by
      apply (div_le_div_iff₀ hsPos hPos).mpr
      rw [one_mul, mul_comm β]
      exact (le_div_iff₀ hβ).mp (hHeight t ht)
    calc
      _ ≤ (1 / (P⁻¹ • γ t).im) * |(w t).re| :=
        mul_le_mul_of_nonneg_right hRec (abs_nonneg _)
      _ = |(w t).re / (P⁻¹ • γ t).im| := by
        rw [abs_div, abs_of_pos hPos, one_div, div_eq_mul_inv, mul_comm]
      _ ≤ _ := mobius_horizontal_flux_abs_le_speed L hDet (γ t) (v t)
  have hIntegral : β ≤ ∫ t in (0 : ℝ)..1, speed t := by
    calc
      β = β / |s| * |∫ t in (0 : ℝ)..1, (w t).re| := by rw [hFTC]; field_simp
      _ ≤ β / |s| * ∫ t in (0 : ℝ)..1, |(w t).re| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs h01) (by positivity)
      _ = ∫ t in (0 : ℝ)..1, β / |s| * |(w t).re| := by rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := intervalIntegral.integral_mono_on h01
        ((continuousOn_const.mul hD.abs).intervalIntegrable_of_Icc h01)
        (hSpeed.intervalIntegrable_of_Icc h01) hPoint
  rw [actual_quotient_arc_hausdorff_measure Γ γ v (Ioo (0 : ℝ) 1) hInj
    (fun t ht => hγ t (Ioo_subset_Icc_self ht)) (hV.mono Ioo_subset_Icc_self) hReg _
    measurableSet_Ioo (Subset.rfl)]
  change ENNReal.ofReal β ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (speed t)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hSpeed.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall (fun t => div_nonneg (norm_nonneg _) (γ t).im_pos.le)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h01]
  exact ENNReal.ofReal_le_ofReal hIntegral

/-- Each regular peripheral boundary loop kept outside the original open
tails contributes at least one circumference β to its physical length.
The frame and the signed nonzero translation are obtained from the deck. -/
theorem original_core_peripheral_loop_penalty
    (β : ℝ) (hβ : 0 < β) (a : Γ) (ha : a ≠ 1) (hTrace : |Matrix.trace (a : SL(2, ℝ)).val| = 2)
    (γ : ℝ → ℍ) (v : ℝ → ℂ)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasStrictDerivAt (fun r => (γ r : ℂ)) (v t) t)
    (hV : ContinuousOn v (Icc (0 : ℝ) 1))
    (hReg : ∀ t ∈ Ioo (0 : ℝ) 1, v t ≠ 0)
    (hInj : InjOn (OrbitSurface.projection Γ ∘ γ) (Ioo (0 : ℝ) 1))
    (hEnd : γ 1 = (a : SL(2, ℝ)) • γ 0)
    (hCore : ∀ t ∈ Icc (0 : ℝ) 1,
      OrbitSurface.projection Γ (γ t) ∈ deepParabolicTruncation Γ (circumferenceDepth β)) :
    ENNReal.ofReal β ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
      ((OrbitSurface.projection Γ ∘ γ) '' Ioo (0 : ℝ) 1) := by
  obtain ⟨P, s, hFrame⟩ := exists_signed_unipotent_frame (a : SL(2, ℝ)) hTrace
  have hs : s ≠ 0 := by
    intro hs
    have h := cuspCoordinates_smul P (a : SL(2, ℝ)) s hFrame UpperHalfPlane.I
    rw [hs, add_zero] at h
    have he : (a : SL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I :=
      (cuspCoordinates P).injective (by simpa only [Prod.mk.eta] using h)
    apply ha (IsCancelSMul.right_cancel a 1 UpperHalfPlane.I ?_)
    change (a : SL(2, ℝ)) • UpperHalfPlane.I = (1 : SL(2, ℝ)) • UpperHalfPlane.I
    rw [one_smul]
    exact he
  exact framed_core_peripheral_loop_penalty Γ β hβ P a s hs hFrame γ v hγ hV hReg hInj hEnd hCore

end WP.V5.Stage1.DenseCuspZero
