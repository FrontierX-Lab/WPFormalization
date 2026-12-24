import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenExteriorEnergy
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.SmoothCapacityEnergy
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Capacity of a compact neighborhood from the same normalized finite
Green source and the physical exterior energy. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- The actual smooth-test energy is bounded below by the reciprocal of
the exterior Green energy bound, using the original weak unit source.
All integrals use the native physical area and gradient. -/
theorem actual_green_compact_test_energy_lower
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hCompact : IsCompact (closure U))
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o}))
    (hBdy : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hUnit : HasGreenUnitSource Γ U o u hHarmonic) (hPos : ∀ q ∈ U \ {o}, 0 ≤ u q)
    (K : Set (OrbitSurface Γ)) (hK : MeasurableSet K) (hKo : o ∈ K)
    (M : ℝ) (hM : 0 < M) (hExterior : ∀ q ∉ K, u q ≤ M)
    (v : OrbitSurface Γ → ℝ) (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ))
    (hSupp : HasCompactSupport v) (hSub : tsupport v ⊆ U)
    (hOne : ∃ V : Set (OrbitSurface Γ), IsOpen V ∧ K ⊆ V ∧ EqOn v (fun _ => 1) V) :
    (ENNReal.ofReal (M + 1))⁻¹ ≤ smoothTestDirichletEnergy Γ v hv := by
  classical
  let O := U \ {o}
  let E := O \ K
  let A := OrbitSurface.area Γ
  let μ := A.restrict E
  let w := greenGradientNorm Γ U o u hHarmonic
  let d := smoothTestDirichletDensity Γ v hv
  let W (q : OrbitSurface Γ) := ENNReal.ofReal (w q)
  let P (q : OrbitSurface Γ) := ENNReal.ofReal (Real.sqrt (d q))
  let X := quotientGradientPair Γ O u v
    (fun z hz => (hHarmonic z hz).1.differentiableAt (by norm_num))
    (fun z _ => (hv z).differentiableAt (by norm_num))
  obtain ⟨V,hV,hKV,hVV⟩ := hOne
  have hv₀ : v o = 1 := hVV (hKV hKo)
  have hvNear : v =ᶠ[𝓝 o] fun _ => v o := by
    filter_upwards [hV.mem_nhds (hKV hKo)] with q hq
    exact (hVV hq).trans hv₀.symm
  have hSource : (∫ q in O, X q ∂A) = 1 :=
    (hUnit v hSupp hSub hvNear (fun z _ => hv z)).trans hv₀
  have hXzero (q : OrbitSurface Γ) (hq : q ∈ O) (hqK : q ∈ K) : X q = 0 := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
    have hZ : OrbitSurface.projection Γ ⁻¹' V ∈ 𝓝 z :=
      (OrbitSurface.continuous_projection Γ).continuousAt.preimage_mem_nhds (hV.mem_nhds (hKV hqK))
    have hGerm : realComplexLift Γ v =ᶠ[𝓝 (z : ℂ)] fun _ => 1 := by
      filter_upwards [UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hZ] with p hp
      obtain ⟨y,hy,rfl⟩ := hp
      exact (realComplexLift_projection Γ v y).trans (hVV hy)
    have hD : fderiv ℝ (realComplexLift Γ v) (z : ℂ) = 0 := by
      rw [hGerm.fderiv_eq]
      exact (hasFDerivAt_const (1 : ℝ) (z : ℂ)).fderiv
    change quotientGradientPair Γ O u v _ _ (OrbitSurface.projection Γ z) = 0
    rw [quotientGradientPair_projection Γ O u v _ _ z hq, hD]
    simp
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hEM : MeasurableSet E := hO.measurableSet.diff hK
  have hInt : (∫ q in E, X q ∂A) = 1 := by
    have hI : (∫ q in O, E.indicator X q ∂A) = ∫ q in E, X q ∂A := by
      rw [setIntegral_indicator hEM, inter_eq_right.mpr sdiff_subset]
    rw [← hI, ← hSource]
    apply setIntegral_congr_fun hO.measurableSet
    intro q hq
    by_cases hqK : q ∈ K
    · have hNo : q ∉ E := fun h => h.2 hqK
      rw [indicator_of_notMem hNo, hXzero q hq hqK]
    · exact indicator_of_mem (show q ∈ E from ⟨hq,hqK⟩) X
  have hN : (1 : ℝ≥0∞) ≤ ∫⁻ q in E, ‖X q‖ₑ ∂A := by
    have hB := enorm_integral_le_lintegral_enorm (μ := μ) X
    change ‖∫ q in E, X q ∂A‖ₑ ≤ _ at hB
    simpa only [hInt, enorm_one] using hB
  have hPair : (∫⁻ q in E, ‖X q‖ₑ ∂A) ≤ ∫⁻ q in E, W q * P q ∂A := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hEM] with q hq
    have hh := green_smooth_test_gradient_pair_abs_le Γ U o u v hHarmonic hv q hq.1
    change |X q| ≤ w q * Real.sqrt (d q) at hh
    rw [← ofReal_norm]
    change ENNReal.ofReal ‖X q‖ ≤ ENNReal.ofReal (w q) * ENNReal.ofReal (Real.sqrt (d q))
    rw [Real.norm_eq_abs, ← ENNReal.ofReal_mul (greenGradientNorm_nonneg Γ U o u hHarmonic q)]
    exact ENNReal.ofReal_le_ofReal hh
  have hWM : Measurable W := (greenGradientNorm_measurable Γ U hU o u hHarmonic).ennreal_ofReal
  have hPM : Measurable P :=
    (Real.continuous_sqrt.comp (smoothTestDirichletDensity_continuous Γ v hv)).measurable.ennreal_ofReal
  have hL₁ : (∫⁻ q in E, W q ^ (2 : ℝ) ∂A) ≤ ENNReal.ofReal (M + 1) := by
    have hEq : (fun q => W q ^ (2 : ℝ)) = fun q => ENNReal.ofReal (w q ^ 2) := by
      funext q
      change (ENNReal.ofReal (w q)) ^ (2 : ℝ) = _
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (greenGradientNorm_nonneg Γ U o u hHarmonic q)]
    simp_rw [hEq]
    exact actual_green_exterior_energy_le Γ U hU hCompact o ho u hCont hBdy hPole hHarmonic
      hUnit hPos K hK M hM hExterior
  have hL₂ : (∫⁻ q in E, P q ^ (2 : ℝ) ∂A) ≤ smoothTestDirichletEnergy Γ v hv := by
    have hEq : (fun q => P q ^ (2 : ℝ)) = fun q => ENNReal.ofReal (d q) := by
      funext q
      change (ENNReal.ofReal (Real.sqrt (d q))) ^ (2 : ℝ) = _
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (smoothTestDirichletDensity_nonneg Γ v hv q)]
    simp_rw [hEq]
    exact setLIntegral_le_lintegral _ _
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hWM.aemeasurable hPM.aemeasurable
  change (∫⁻ q in E, W q * P q ∂A) ≤
    (∫⁻ q in E, W q ^ (2 : ℝ) ∂A) ^ (1 / 2 : ℝ) *
    (∫⁻ q in E, P q ^ (2 : ℝ) ∂A) ^ (1 / 2 : ℝ) at hHolder
  have hPow := (hN.trans (hPair.trans hHolder))
  have hBound : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (M + 1) * smoothTestDirichletEnergy Γ v hv := by
    have hB := pow_le_pow_left' hPow 2
    rw [one_pow, mul_pow, rpow_half_sq, rpow_half_sq] at hB
    exact hB.trans (by gcongr)
  have hM₁ : 0 < M + 1 := by positivity
  have hN₂ : (ENNReal.ofReal (M + 1))⁻¹ * 1 ≤
      (ENNReal.ofReal (M + 1))⁻¹ *
        (ENNReal.ofReal (M + 1) * smoothTestDirichletEnergy Γ v hv) := by gcongr
  rwa [mul_one, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hM₁).ne'
    ENNReal.ofReal_ne_top, one_mul] at hN₂

end WP.V5.Local.ConformalWitness.AnchoredHull
