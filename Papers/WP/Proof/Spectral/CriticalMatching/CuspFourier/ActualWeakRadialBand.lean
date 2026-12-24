import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.ActualWeakCuspBand

/-! Strong radial restriction of the original surface form approximation
on every finite cusp window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.CuspFourier

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.CuspPhysicalArea

/-- Radial coordinate first, literal period-one angle second. -/
def radialBandMeasure (R : ℝ) : Measure Plane :=
  (volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 1))

private theorem radialBandCoordinates_preserving (Y R : ℝ) :
    MeasurePreserving (fun p : Plane => (p.2, Y + p.1))
      (radialBandMeasure R) (angularBandMeasure Y (Y + R)) := by
  have hshift : MeasurePreserving (fun t : ℝ => Y + t)
      (volume.restrict (Ioc 0 R)) (volume.restrict (Icc Y (Y + R))) := by
    rw [← restrict_Ioc_eq_restrict_Icc (a := Y) (b := Y + R)]
    have hPre : (fun t : ℝ => Y + t) ⁻¹' Ioc Y (Y + R) = Ioc 0 R := by
      ext t
      exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    rw [← hPre]
    exact (measurePreserving_add_left (volume : Measure ℝ) Y).restrict_preimage measurableSet_Ioc
  exact ((MeasurePreserving.id (volume.restrict (Ioc (0 : ℝ) 1))).prod hshift).comp
    Measure.measurePreserving_swap

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem radial_band_derivative_bound (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (a b : ℝ) (ha : 1 / (2 * Real.sinh (1 / 4)) < a)
    {f : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ} (hgrad : IsWeakGradient Γ f gx gy) :
    let D := moebiusWeakGradientY (C.scaling j)⁻¹ gx gy
    AEStronglyMeasurable D (angularBandMeasure a b) ∧
      eLpNorm D 2 (angularBandMeasure a b) ^ (2 : ℕ) ≤ weakEnergy Γ f := by
  let P := C.scaling j
  let D := moebiusWeakGradientY P⁻¹ gx gy
  have ha0 : 0 < a := lt_trans (by positivity : 0 < 1 / (2 * Real.sinh (1 / 4))) ha
  have hm : AEStronglyMeasurable D (angularBandMeasure a b) :=
    (actual_cusp_full_weak_gradient Γ P hgrad).2.2.1.aestronglyMeasurable.mono_measure
      (angularBandMeasure_le b ha0)
  refine ⟨hm, ?_⟩
  change eLpNorm D 2 (angularBandMeasure a b) ^ (2 : ℕ) ≤ weakEnergy Γ f
  have hn : eLpNorm D 2 (angularBandMeasure a b) ^ (2 : ℕ) =
      ∫⁻ p, ENNReal.ofReal (‖D p‖ ^ 2) ∂angularBandMeasure a b := by
    simpa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hm
  rw [hn]
  refine le_trans ?_ (actual_cusp_period_band_piece_energy_le Γ C j a b ha hgrad)
  rw [← actual_framed_period_band_energy_eq Γ P a b ha0 hgrad]
  exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))

/-- The original radial energy on any finite physical cusp band is bounded
by the full surface weak Dirichlet energy with constant one. -/
theorem actual_cusp_radial_band_energy_le (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (Y R : ℝ) (hdeep : 1 / (2 * Real.sinh (1 / 4)) < Y)
    {f : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ} (hgrad : IsWeakGradient Γ f gx gy) :
    (∫⁻ p : Plane, ENNReal.ofReal (‖moebiusWeakGradientY (C.scaling j)⁻¹ gx gy
        (p.2, Y + p.1)‖ ^ 2) ∂radialBandMeasure R) ≤ weakEnergy Γ f := by
  let D := moebiusWeakGradientY (C.scaling j)⁻¹ gx gy
  let T := fun p : Plane => (p.2, Y + p.1)
  have hBand := radial_band_derivative_bound Γ C j Y (Y + R) hdeep hgrad
  have hMP := radialBandCoordinates_preserving Y R
  have hm : AEStronglyMeasurable (D ∘ T) (radialBandMeasure R) :=
    hBand.1.comp_measurePreserving hMP
  have hn : eLpNorm (D ∘ T) 2 (radialBandMeasure R) ^ (2 : ℕ) =
      ∫⁻ p, ENNReal.ofReal (‖(D ∘ T) p‖ ^ 2) ∂radialBandMeasure R := by
    simpa [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hm
  change (∫⁻ p, ENNReal.ofReal (‖(D ∘ T) p‖ ^ 2) ∂radialBandMeasure R) ≤ _
  rw [← hn, eLpNorm_comp_measurePreserving hBand.1 hMP]
  exact hBand.2

private theorem radial_framed_derivative_sub (P : SL(2, ℝ)) (gx gy hx hy : Plane → ℂ) :
    moebiusWeakGradientY P (gx - hx) (gy - hy) =
      moebiusWeakGradientY P gx gy - moebiusWeakGradientY P hx hy := by
  funext p
  simp only [moebiusWeakGradientY, coordinateCotangent_apply, Pi.sub_apply, smul_sub]
  abel

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem framed_plane_pullback (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (f : ActualPDE.Surface Γ → ℂ) {p : Plane} (hp : 0 < p.2) :
    Cusps.pullback C f j p.1 p.2 = (planeLift Γ f ∘ moebiusPlane (C.scaling j)) p := by
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
  change Cusps.pullback C f j z.re z.im = planeLift Γ f (moebiusPlane (C.scaling j) (z.re, z.im))
  rw [atlas_pullback_physical, moebiusPlane_actual]
  exact (actual_complex_lift_projection Γ f (C.scaling j • z)).symm

private theorem smooth_framed_radial_hasDerivAt (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (f : ActualPDE.Surface Γ → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable Γ f)
    (θ Y u : ℝ) (hy : 0 < Y + u) :
    HasDerivAt (fun t => Cusps.pullback C f j θ (Y + t))
      (fderiv ℝ (planeLift Γ f ∘ moebiusPlane (C.scaling j)) (θ, Y + u) (0, 1)) u := by
  let P := C.scaling j
  let v := planeLift Γ f ∘ moebiusPlane P
  have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hFC : ContDiffOn ℝ 1 v upperPlane :=
    (actual_smooth_plane_C1 Γ f hf).comp (contDiffOn_moebiusPlane P) (moebiusPlane_maps_upper P)
  have hDiff : DifferentiableAt ℝ v (θ, Y + u) :=
    (hFC.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hy)
  have hVert : HasDerivAt (fun t : ℝ => (θ,Y + t)) (0, 1) u :=
    (hasDerivAt_const u θ).prodMk (by simpa only [id_eq] using (hasDerivAt_id u).const_add Y)
  refine (hDiff.hasFDerivAt.comp_hasDerivAt u hVert).congr_of_eventuallyEq ?_
  have hPos : {t : ℝ | 0 < Y + t} ∈ 𝓝 u :=
    (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds hy
  filter_upwards [hPos] with t ht
  exact framed_plane_pullback Γ C j f (p := (θ, Y + t)) ht

private theorem smooth_framed_radial_derivative_ae (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (a b : ℝ) (ha : 0 < a) (f : ActualPDE.Surface Γ → ℂ)
    (hf : ActualPDE.IsSmoothSquareIntegrable Γ f) :
    (fun p : Plane => fderiv ℝ (planeLift Γ f ∘ moebiusPlane (C.scaling j)) p (0, 1))
      =ᵐ[angularBandMeasure a b] moebiusWeakGradientY (C.scaling j)⁻¹
        (fun p => fderiv ℝ (planeLift Γ f) p (1, 0))
        (fun p => fderiv ℝ (planeLift Γ f) p (0, 1)) := by
  let P := C.scaling j
  let u := planeLift Γ f ∘ moebiusPlane P
  let fx := fun p => fderiv ℝ (planeLift Γ f) p (1, 0)
  let fy := fun p => fderiv ℝ (planeLift Γ f) p (0, 1)
  have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hFC : ContDiffOn ℝ 1 u upperPlane :=
    (actual_smooth_plane_C1 Γ f hf).comp (contDiffOn_moebiusPlane P) (moebiusPlane_maps_upper P)
  have hW : WeakGradientOn upperPlane u (moebiusWeakGradientX P⁻¹ fx fy)
      (moebiusWeakGradientY P⁻¹ fx fy) :=
    actual_cusp_full_weak_gradient Γ P (actual_C1_plane_weak_gradient Γ f
      (actual_smooth_plane_C1 Γ f hf))
  exact (weakGradientOn_unique hO (weakGradientOn_of_C1 hO u hFC) hW).2.filter_mono
    (ae_mono (angularBandMeasure_le b ha))

/-- One actual compact smooth surface approximation pulls back strongly
in both mass and radial derivative on every finite window of the original
cusp. The actual transported weak derivative is used, with no new field. -/
theorem actual_cusp_strong_radial_band_approximation (C : Cusps.CuspAtlas Γ) (j : Fin C.count)
    (Y : ℝ) (hdeep : 1 / (2 * Real.sinh (1 / 4)) < Y)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    {gx gy : Plane → ℂ} (hgrad : IsWeakGradient Γ f gx gy) (hE : weakEnergy Γ f < ⊤) :
    let value := fun p : Plane => Cusps.pullback C f j p.2 (Y + p.1)
    let radial := fun p : Plane => moebiusWeakGradientY (C.scaling j)⁻¹ gx gy (p.2, Y + p.1)
    ∃ (F : ℕ → ActualPDE.Surface Γ → ℂ),
      (∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (F n)) ∧ (∀ n, HasCompactSupport (F n)) ∧
      let seq := fun n (p : Plane) => Cusps.pullback C (F n) j p.2 (Y + p.1)
      let dseq := fun n (p : Plane) => fderiv ℝ
        (planeLift Γ (F n) ∘ moebiusPlane (C.scaling j)) (p.2, Y + p.1) (0, 1)
      (∀ n θ u, 0 ≤ u → HasDerivAt (fun t => seq n (t, θ)) (dseq n (u, θ)) u) ∧
      ∀ R : ℝ, MemLp value 2 (radialBandMeasure R) ∧ MemLp radial 2 (radialBandMeasure R) ∧
        (∀ n, MemLp (seq n) 2 (radialBandMeasure R)) ∧ (∀ n, MemLp (dseq n) 2 (radialBandMeasure R)) ∧
        Tendsto (fun n => eLpNorm (seq n - value) 2 (radialBandMeasure R)) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (dseq n - radial) 2 (radialBandMeasure R)) atTop (𝓝 0) := by
  let v := hf.toLp f
  let P := C.scaling j
  have hY : 0 < Y := lt_trans (by positivity : 0 < 1 / (2 * Real.sinh (1 / 4))) hdeep
  have hv : WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG v < ⊤ :=
    (ApprovedClassical.actual_form_dictionary Γ hG f hf).symm ▸ hE
  obtain ⟨F,hF,hCompact,hFE,hFM,hConv,_⟩ :=
    WP.V5.Spectral.GeneralCuspNorm.actual_original_finite_energy_compact_approximation Γ hG v hv
  let value := fun p : Plane => Cusps.pullback C f j p.1 p.2
  let radial := moebiusWeakGradientY P⁻¹ gx gy
  let seq n := fun p : Plane => Cusps.pullback C (F n) j p.1 p.2
  let dseq n := fun p : Plane => fderiv ℝ (planeLift Γ (F n) ∘ moebiusPlane P) p (0, 1)
  let gxF n := fun p => fderiv ℝ (planeLift Γ (F n)) p (1, 0)
  let gyF n := fun p => fderiv ℝ (planeLift Γ (F n)) p (0, 1)
  let dF n := moebiusWeakGradientY P⁻¹ (gxF n) (gyF n)
  have hweak (n : ℕ) : IsWeakGradient Γ (F n) (gxF n) (gyF n) :=
    actual_C1_plane_weak_gradient Γ _ (actual_smooth_plane_C1 Γ _ (hF n))
  have hEnergy (n : ℕ) : weakEnergy Γ (F n) < ⊤ :=
    (ApprovedClassical.actual_form_dictionary Γ hG (F n) (hF n).2) ▸ hFE n
  have hErr (n : ℕ) : weakEnergy Γ (f - F n) =
      WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (v - (hF n).2.toLp (F n)) := by
    rw [← ApprovedClassical.actual_form_dictionary Γ hG _ (hf.sub (hF n).2), MemLp.toLp_sub]
  refine ⟨F,hF,hCompact,?_,?_⟩
  · intro n θ u hu
    exact smooth_framed_radial_hasDerivAt Γ C j (F n) (hF n) θ Y u
      (add_pos_of_pos_of_nonneg hY hu)
  · intro R
    let b := Y + R
    let μ := angularBandMeasure Y b
    let swapShift := fun p : Plane => (p.2, Y + p.1)
    have hMP : MeasurePreserving swapShift (radialBandMeasure R) μ :=
      radialBandCoordinates_preserving Y R
    have hValue : MemLp value 2 μ := (actual_cusp_pullback_band_L2 Γ C j Y b hdeep f hf).1
    have hRadial : MemLp radial 2 μ := angular_memLp_of_sq_le hE
      (radial_band_derivative_bound Γ C j Y b hdeep hgrad).2
    have hSeq (n : ℕ) : MemLp (seq n) 2 μ :=
      (actual_cusp_pullback_band_L2 Γ C j Y b hdeep (F n) (hF n).2).1
    have hDe (n : ℕ) : dseq n =ᵐ[μ] dF n :=
      smooth_framed_radial_derivative_ae Γ C j Y b hY (F n) (hF n)
    have hDSeq (n : ℕ) : MemLp (dseq n) 2 μ := by
      have hD := radial_band_derivative_bound Γ C j Y b hdeep (hweak n)
      exact (angular_memLp_of_sq_le (hEnergy n) hD.2).ae_eq (hDe n).symm
    have hL2 : Tendsto (fun n => eLpNorm (seq n - value) 2 μ) atTop (𝓝 0) := by
      have hM : Tendsto (fun n => eLpNorm (F n - f) 2 (ActualPDE.surfaceArea Γ)) atTop (𝓝 0) := by
        simpa only [v, Lp.edist_toLp_toLp] using tendsto_iff_edist_tendsto_0.mp hFM
      have hK : ENNReal.ofReal (b ^ 2) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
      have hlim : Tendsto (fun n => ENNReal.ofReal (b ^ 2) ^ (1 / 2 : ℝ) *
          eLpNorm (F n - f) 2 (ActualPDE.surfaceArea Γ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hM (Or.inr hK)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
      have hSub : seq n - value = fun p : Plane => Cusps.pullback C (F n - f) j p.1 p.2 := by
        funext p
        by_cases hp : 0 < p.2 <;> simp [seq,value,Cusps.pullback,hp]
      rw [hSub]
      exact (actual_cusp_pullback_band_L2 Γ C j Y b hdeep (F n - f) ((hF n).2.sub hf)).2
    have hDL2 : Tendsto (fun n => eLpNorm (dseq n - radial) 2 μ) atTop (𝓝 0) := by
      apply sq_le_tendsto_zero hConv
      intro n
      have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
      have hW : IsWeakGradient Γ (f - F n) (gx - gxF n) (gy - gyF n) := by
        unfold IsWeakGradient
        rw [ambient_planeLift_sub]
        exact WP.Spectral.RelativeGeodesic.actual_weakGradientOn_sub hO hgrad (hweak n)
      have hNorm := (radial_band_derivative_bound Γ C j Y b hdeep hW).2
      change eLpNorm (moebiusWeakGradientY P⁻¹ (gx - gxF n) (gy - gyF n))
        2 μ ^ (2 : ℕ) ≤ weakEnergy Γ (f - F n) at hNorm
      rw [radial_framed_derivative_sub, hErr n] at hNorm
      rw [eLpNorm_congr_ae ((hDe n).sub EventuallyEq.rfl), eLpNorm_sub_comm]
      exact hNorm
    refine ⟨hValue.comp_measurePreserving hMP, hRadial.comp_measurePreserving hMP,
      fun n => (hSeq n).comp_measurePreserving hMP, fun n => (hDSeq n).comp_measurePreserving hMP,?_,?_⟩
    · apply hL2.congr'
      exact Eventually.of_forall fun n => (eLpNorm_comp_measurePreserving
        ((hSeq n).sub hValue).aestronglyMeasurable hMP).symm
    · apply hDL2.congr'
      exact Eventually.of_forall fun n => (eLpNorm_comp_measurePreserving
        ((hDSeq n).sub hRadial).aestronglyMeasurable hMP).symm

end WP.V5.Stage1.CuspFourier
