import Papers.WP.Proof.Probability.OriginalPinnedRadialOuterWindowDensity
import Papers.WP.Proof.Probability.OriginalWienerPinnedRadialScaling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGPlanePhysicalWindowDensity

/-! Transport the exact original pinned exterior-window law into the
physical finite excursion and the actual real CLG window coordinates. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw
private abbrev RealWindow (a : ℝ≥0) := C(Icc (0:ℝ) (a:ℝ),ℝ)

private def realWindowTime (a : ℝ≥0) : C(Icc (0:ℝ) (a:ℝ),Iic a) :=
  ⟨fun u => ⟨u.val.toNNReal,mem_Iic.mpr (Real.toNNReal_le_iff_le_coe.mpr u.property.2)⟩,by fun_prop⟩

private def realWindow (a : ℝ≥0) (g : C(Iic a,ℝ)) : RealWindow a :=
  g.comp (realWindowTime a)

private theorem measurable_realWindow (a : ℝ≥0) : Measurable (realWindow a) :=
  ContinuousMap.measurable_iff_eval.mpr fun u => ContinuousMap.measurable_eval (realWindowTime a u)

private theorem realWindow_original (a : ℝ≥0) (B : Ω) :
    realWindow a (wienerPast a (radialWiener B)) = clgRadialWienerWindow a B := by
  ext u
  exact (clgRadialWienerWindow_apply a B u).symm

private def finiteCompactRealWindowPair (a s b : ℝ≥0) (g : C(Iic (a+s+b),ℝ)) :
    RealWindow a × RealWindow b :=
  (g.comp ⟨fun u => ⟨u.val.toNNReal,mem_Iic.mpr
      ((Real.toNNReal_le_iff_le_coe.mpr u.property.2).trans
        ((le_add_of_nonneg_right s.prop).trans (le_add_of_nonneg_right b.prop)))⟩,by fun_prop⟩,
    g.comp ⟨fun u => ⟨a+s+b-u.val.toNNReal,mem_Iic.mpr tsub_le_self⟩,by fun_prop⟩)

private theorem measurable_finiteCompactRealWindowPair (a s b : ℝ≥0) :
    Measurable (finiteCompactRealWindowPair a s b) := by
  apply Measurable.prodMk
  · exact ContinuousMap.measurable_iff_eval.mpr fun u => ContinuousMap.measurable_eval _
  · exact ContinuousMap.measurable_iff_eval.mpr fun u => ContinuousMap.measurable_eval _

private theorem finiteCompactRealWindowPair_eq_pinned (a s b : ℝ≥0) (B : Ω) :
    finiteCompactRealWindowPair a s b (wienerCompactPinnedRadius (a+s+b) B) =
      (realWindow a (pinnedRadialOuterWindows a s b B).1,realWindow b (pinnedRadialOuterWindows a s b B).2) := by
  rw [← wienerPast_pinnedRadialWiener]
  rfl

private theorem finiteCompactRealWindowPair_eq_finite (a s b : ℝ≥0) (T : ℝ)
    (hT : (↑(a+s+b):ℝ) = T) (e : C(ℝ,ℝ)) :
    finiteCompactRealWindowPair a s b (compactRadialLifetime (a+s+b) e) =
      ((clgFiniteLifetimeReadout T (a:ℝ) (b:ℝ) e).1,(clgFiniteLifetimeReadout T (a:ℝ) (b:ℝ) e).2.1) := by
  apply Prod.ext
  · ext u
    change e (↑(u.val.toNNReal):ℝ) = e u.val
    rw [Real.coe_toNNReal _ u.property.1]
  · ext u
    change e (↑(a+s+b-u.val.toNNReal):ℝ) = e (T-u.val)
    have h : u.val.toNNReal ≤ a+s+b :=
      (Real.toNNReal_le_iff_le_coe.mpr u.property.2).trans
        (le_add_of_nonneg_left ((a+s).prop))
    rw [NNReal.coe_sub h,hT,Real.coe_toNNReal _ u.property.1]

/-- The real exterior windows of the actual scaled excursion have the
exact joint heat weight against two independent original BES windows. -/
theorem original_clgFiniteOuterWindows_lintegral
    (Λ : ℝ) (hΛ : 0 < Λ) (a s b : ℝ≥0) (ha : 0 < a) (hs : 0 < s) (hb : 0 < b)
    (hT : a+s+b = (Λ^4).toNNReal) (φ : RealWindow a × RealWindow b → ℝ≥0∞)
    (hφ : Measurable φ) :
    let μ := (scaledExcursionRadialBridgeLaw Λ).toMeasure
    let f := clgFiniteLifetimeReadout (Λ^4) (a:ℝ) (b:ℝ)
    let M := radialPinningHeat (a+s+b) 0
    (∫⁻ e, φ ((f e).1,(f e).2.1) ∂μ) =
      ∫⁻ A, ∫⁻ B, M⁻¹ * ENNReal.ofReal (radialEndpointCoefficient s
        (clgWindowFinalHeight a (clgRadialWienerWindow a A))
        (clgWindowFinalHeight b (clgRadialWienerWindow b B))) *
        φ (clgRadialWienerWindow a A,clgRadialWienerWindow b B) ∂P ∂P := by
  intro μ f M
  let T := a+s+b
  let E := finiteCompactRealWindowPair a s b
  let U (p : C(Iic a,ℝ) × C(Iic b,ℝ)) := (realWindow a p.1,realWindow b p.2)
  have hTime : (T:ℝ) = Λ^4 := by change (↑(a+s+b):ℝ) = _; rw [hT,Real.coe_toNNReal _ (by positivity)]
  have hE : Measurable E := measurable_finiteCompactRealWindowPair a s b
  have hU : Measurable U := ((measurable_realWindow a).comp measurable_fst).prodMk
    ((measurable_realWindow b).comp measurable_snd)
  have hPinned : P.map (wienerCompactPinnedRadius T) = μ.map (compactRadialLifetime T) := by
    change P.map (wienerCompactPinnedRadius (a+s+b)) = μ.map (compactRadialLifetime (a+s+b))
    rw [hT]
    exact original_pinnedRadius_scaledExcursion_law Λ hΛ
  have hFinal (u : ℝ≥0) (B : Ω) :
      clgWindowFinalHeight u (clgRadialWienerWindow u B) = radialWiener B u := by
    unfold clgWindowFinalHeight
    rw [clgRadialWienerWindow_apply]
    simp
  calc
    _ = ∫⁻ e, φ (E (compactRadialLifetime T e)) ∂μ := by
      apply lintegral_congr
      intro e
      exact congrArg φ (finiteCompactRealWindowPair_eq_finite a s b (Λ^4) hTime e).symm
    _ = ∫⁻ p, φ (E p) ∂μ.map (compactRadialLifetime T) :=
      (lintegral_map (hφ.comp hE) (measurable_compactRadialLifetime T)).symm
    _ = ∫⁻ B, φ (E (wienerCompactPinnedRadius T B)) ∂P := by
      rw [← hPinned]
      exact lintegral_map (hφ.comp hE) (measurable_wienerCompactPinnedRadius T)
    _ = ∫⁻ B, φ (U (pinnedRadialOuterWindows a s b B)) ∂P := by
      simp only [E,U,T,finiteCompactRealWindowPair_eq_pinned]
    _ = _ := by
      have h := original_pinnedRadial_outerWindows_lintegral a s b ha hs hb (φ ∘ U) (hφ.comp hU)
      change (∫⁻ B, φ (U (pinnedRadialOuterWindows a s b B)) ∂P) =
        ∫⁻ A, ∫⁻ B, M⁻¹ * ENNReal.ofReal
          (radialEndpointCoefficient s (radialWiener A a) (radialWiener B b)) *
          φ (realWindow a (wienerPast a (radialWiener A)),
            realWindow b (wienerPast b (radialWiener B))) ∂P ∂P at h
      simpa only [hFinal,realWindow_original] using h

end WP.V5.Brownian.TangentCoding
