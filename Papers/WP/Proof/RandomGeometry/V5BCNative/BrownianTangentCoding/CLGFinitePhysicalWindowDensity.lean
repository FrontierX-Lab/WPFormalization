import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGFiniteOuterWindowLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGFiniteMinimumKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGFinitePositiveBridge

/-! The actual finite physical triplet density against two independent
original radial windows and Lebesgue minimum height. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

private abbrev P := radialWienerCoordinatesLaw
private abbrev Window (a : ℝ≥0) := C(Icc (0:ℝ) (a:ℝ),ℝ)

private theorem measurable_finalHeight (a : ℝ≥0) : Measurable (clgWindowFinalHeight a) :=
  ContinuousMap.measurable_eval _

private theorem measurable_windowHeat (a s b : ℝ≥0) :
    Measurable (fun p : Window a × Window b =>
      (radialPinningHeat (a+s+b) 0)⁻¹ * ENNReal.ofReal
        (radialEndpointCoefficient s (clgWindowFinalHeight a p.1) (clgWindowFinalHeight b p.2))) := by
  have hx := (measurable_finalHeight a).comp (measurable_fst : Measurable (Prod.fst : Window a × Window b → Window a))
  have hy := (measurable_finalHeight b).comp (measurable_snd : Measurable (Prod.snd : Window a × Window b → Window b))
  apply measurable_const.mul
  unfold radialEndpointCoefficient gaussianPDFReal
  fun_prop

private theorem ae_finiteEndpoints_pos (Λ : ℝ) (hΛ : 0 < Λ) (x y : ℝ)
    (hx : x ∈ Ioo (0:ℝ) (Λ^4)) (hy : y ∈ Ioo (0:ℝ) (Λ^4)) :
    ∀ᵐ e ∂(scaledExcursionRadialBridgeLaw Λ).toMeasure, 0 < e x ∧ 0 < e y := by
  change ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure.map (scaledRadialLifetime Λ),
    0 < e x ∧ 0 < e y
  have hE : MeasurableSet {e : C(ℝ,ℝ) | 0 < e x ∧ 0 < e y} :=
    (measurableSet_lt measurable_const (ContinuousMap.measurable_eval x)).inter
      (measurableSet_lt measurable_const (ContinuousMap.measurable_eval y))
  apply (ae_map_iff (measurable_scaledRadialLifetime Λ).aemeasurable hE).2
  filter_upwards [ae_positive_interior_normalizedExcursion] with e hE
  have hT : 0 < Λ^4 := pow_pos hΛ 4
  have h (r : ℝ) (hr : r ∈ Ioo (0:ℝ) (Λ^4)) : 0 < scaledRadialLifetime Λ e r := by
    have hr' : r/Λ^4 ∈ Ioo (0:ℝ) 1 := ⟨div_pos hr.1 hT,(div_lt_one hT).mpr hr.2⟩
    change 0 < Λ^2 * e (r/Λ^4)
    exact mul_pos (pow_pos hΛ 2) (hE _ hr')
  exact ⟨h x hx,h y hy⟩

/-- The original scaled finite excursion has the exact joint density of
its complete two real windows and its actual middle minimum. -/
theorem clgFiniteLifetimeReadout_exteriorMinimum_law
    (Λ : ℝ) (hΛ : 0 < Λ) (a s b : ℝ≥0) (ha : 0 < a) (hs : 0 < s) (hb : 0 < b)
    (hT : a+s+b = (Λ^4).toNNReal) :
    (scaledExcursionRadialBridgeLaw Λ).toMeasure.map (clgFiniteLifetimeReadout (Λ^4) (a:ℝ) (b:ℝ)) =
      ((P.map (clgRadialWienerWindow a)).prod ((P.map (clgRadialWienerWindow b)).prod (volume : Measure ℝ))).withDensity
        (fun p : CLGLifetimeTriplet (a:ℝ) (b:ℝ) =>
          ((radialPinningHeat (a+s+b) 0)⁻¹ * ENNReal.ofReal (radialEndpointCoefficient s
            (clgWindowFinalHeight a p.1) (clgWindowFinalHeight b p.2.1))) *
              clgFiniteMinimumDensity s (clgWindowFinalHeight a p.1)
                (clgWindowFinalHeight b p.2.1) p.2.2) := by
  let μ := (scaledExcursionRadialBridgeLaw Λ).toMeasure
  let R := clgFiniteLifetimeReadout (Λ^4) (a:ℝ) (b:ℝ)
  let T := CLGLifetimeTriplet (a:ℝ) (b:ℝ)
  let Q := Window a × Window b
  let A := P.map (clgRadialWienerWindow a)
  let B := P.map (clgRadialWienerWindow b)
  let x (p : Q) := clgWindowFinalHeight a p.1
  let y (p : Q) := clgWindowFinalHeight b p.2
  let D (p : Q) (z : ℝ) := clgFiniteMinimumDensity s (x p) (y p) z
  let W (p : Q) := (radialPinningHeat (a+s+b) 0)⁻¹ *
    ENNReal.ofReal (radialEndpointCoefficient s (x p) (y p))
  let w (p : T) := W (p.1,p.2.1) * D (p.1,p.2.1) p.2.2
  have hx : Measurable x := (measurable_finalHeight a).comp measurable_fst
  have hy : Measurable y := (measurable_finalHeight b).comp measurable_snd
  have hD : Measurable (fun p : Q × ℝ => D p.1 p.2) :=
    measurable_clgFiniteMinimumDensity s (hx.comp measurable_fst) (hy.comp measurable_fst) measurable_snd
  have hW : Measurable W := measurable_windowHeat a s b
  have hPair : Measurable (fun p : T => (p.1,p.2.1)) := measurable_fst.prodMk measurable_snd.fst
  have hw : Measurable w := (hW.comp hPair).mul (hD.comp (hPair.prodMk measurable_snd.snd))
  have hSum : (a:ℝ)+(s:ℝ)+(b:ℝ) = Λ^4 := by
    have h := congrArg (fun t : ℝ≥0 => (t:ℝ)) hT
    simpa only [NNReal.coe_add,Real.coe_toNNReal _ (pow_nonneg hΛ.le 4)] using h
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hGap : (a:ℝ)+(b:ℝ) ≤ Λ^4 := by linarith
  have hR : Measurable R := measurable_clgFiniteLifetimeReadout (Λ^4) (a:ℝ) (b:ℝ) hGap
  have hAE : ∀ᵐ e ∂μ, 0 < e (a:ℝ) ∧ 0 < e (Λ^4-(b:ℝ)) :=
    ae_finiteEndpoints_pos Λ hΛ _ _
      ⟨ha',by linarith⟩ ⟨by linarith,by linarith⟩
  change μ.map R = (A.prod (B.prod (volume : Measure ℝ))).withDensity w
  refine Measure.ext fun S hS => ?_
  let φ : T → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hφ : Measurable φ := measurable_const.indicator hS
  let Ψ (p : Q) := ∫⁻ z, φ (p.1,p.2,z) ∂(volume : Measure ℝ).withDensity (D p)
  let J (p : Q × ℝ) := D p.1 p.2 * φ (p.1.1,p.1.2,p.2)
  have hJ : Measurable J := hD.mul
    (hφ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hΨeq (p : Q) : Ψ p = ∫⁻ z, J (p,z) ∂volume :=
    lintegral_withDensity_eq_lintegral_mul _ (hD.comp measurable_prodMk_left)
      (hφ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hΨ : Measurable Ψ := by
    rw [show Ψ = (fun p => ∫⁻ z, J (p,z) ∂volume) from funext hΨeq]
    exact hJ.lintegral_prod_right'
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS]
  change (∫⁻ p, φ p ∂μ.map R) = ∫⁻ p, φ p ∂(A.prod (B.prod (volume : Measure ℝ))).withDensity w
  calc
    _ = ∫⁻ e, φ (R e) ∂μ := lintegral_map hφ hR
    _ = ∫⁻ e, ∫⁻ m, φ ((R e).1,(R e).2.1,compactWienerMinimum s m)
        ∂originalPositiveBridgeKernel s (e (a:ℝ),e (Λ^4-(b:ℝ))) ∂μ :=
      original_clgFiniteLifetimeReadout_positiveBridge_lintegral Λ hΛ a s b ha hs hb hT φ hφ
    _ = ∫⁻ e, Ψ ((R e).1,(R e).2.1) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hAE] with e he
      let F (z : ℝ) := φ ((R e).1,(R e).2.1,z)
      have hF : Measurable F := hφ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      change (∫⁻ m, F (compactWienerMinimum s m)
        ∂originalPositiveBridgeKernel s (e (a:ℝ),e (Λ^4-(b:ℝ)))) = _
      calc
        _ = ∫⁻ z, F z ∂(originalPositiveBridgeKernel s (e (a:ℝ),e (Λ^4-(b:ℝ)))).map
          (compactWienerMinimum s) := (lintegral_map hF (measurable_compactWienerMinimum s)).symm
        _ = _ := by
          rw [originalPositiveBridgeKernel_minimum_withDensity s hs _ _ he.1 he.2] <;> rfl
    _ = ∫⁻ L, ∫⁻ Rgt, W (L,Rgt) * Ψ (L,Rgt) ∂B ∂A := by
      have h := original_clgFiniteOuterWindows_lintegral Λ hΛ a s b ha hs hb hT Ψ hΨ
      have hL := measurable_clgRadialWienerWindow a
      have hRgt := measurable_clgRadialWienerWindow b
      refine h.trans ?_
      have hOuter : Measurable (fun L : Window a =>
          ∫⁻ Rgt, W (L,Rgt) * Ψ (L,Rgt) ∂B) := (hW.mul hΨ).lintegral_prod_right'
      rw [lintegral_map hOuter hL]
      apply lintegral_congr
      intro L
      let leftWindow := clgRadialWienerWindow a L
      have hInner : Measurable (fun Rgt : Window b => W (leftWindow,Rgt) * Ψ (leftWindow,Rgt)) :=
        (hW.mul hΨ).comp (measurable_const.prodMk measurable_id)
      exact (lintegral_map hInner hRgt).symm
    _ = ∫⁻ L, ∫⁻ Rgt, ∫⁻ z, w (L,Rgt,z) * φ (L,Rgt,z) ∂volume ∂B ∂A := by
      apply lintegral_congr
      intro L
      apply lintegral_congr
      intro Rgt
      rw [hΨeq]
      have hSlice : Measurable (fun z => J ((L,Rgt),z)) := hJ.comp measurable_prodMk_left
      rw [← lintegral_const_mul _ hSlice]
      apply lintegral_congr
      intro z
      change W (L,Rgt) * (D (L,Rgt) z * φ (L,Rgt,z)) = (W (L,Rgt) * D (L,Rgt) z) * φ (L,Rgt,z)
      exact (mul_assoc _ _ _).symm
    _ = ∫⁻ p, w p * φ p ∂A.prod (B.prod (volume : Measure ℝ)) := by
      have hφw : Measurable (fun p => w p * φ p) := hw.mul hφ
      calc
        _ = ∫⁻ L, ∫⁻ r, w (L,r) * φ (L,r) ∂B.prod (volume : Measure ℝ) ∂A := by
          apply lintegral_congr
          intro L
          have hSlice : Measurable (fun r : Window b × ℝ => w (L,r) * φ (L,r)) :=
            hφw.comp (measurable_const.prodMk measurable_id)
          exact (lintegral_prod _ hSlice.aemeasurable).symm
        _ = _ := (lintegral_prod _ hφw.aemeasurable).symm
    _ = _ := (lintegral_withDensity_eq_lintegral_mul _ hw hφ).symm

end WP.V5.Brownian.TangentCoding
