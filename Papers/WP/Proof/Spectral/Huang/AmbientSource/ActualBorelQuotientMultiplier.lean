import Papers.WP.Proof.Spectral.Huang.AmbientSource.ReducedBorelSpectralRange
import Papers.WP.Proof.Spectral.Huang.AmbientSource.RankOneDiagonalTrace
import Papers.WP.Proof.Spectral.Huang.AmbientSource.NativeBruinCutCoefficients
import Papers.WP.Proof.Spectral.Huang.AmbientSource.OriginalPolynomialSpectralReadout
import Papers.WP.Proof.Spectral.Huang.Detector.AreaBounds

/-! The bounded Borel quotient multiplier on the original physical L²,
using the actual normalized isometric spectral coefficients. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w d

namespace WP.V5.AmbientSpectral
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.HuangContinuous
open WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.MultiplierProperties
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open Set Filter MeasureTheory Polynomial
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal CStarAlgebra ComplexConjugate

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Area" => QuotientSurface.area Surface
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "NativeL2" => ActualPDE.L2Space Γ
local notation "U" => sourceNativeL2Equiv Surface (hc g n X) (sourceLift W g n hs X)

variable {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (b : HuangBump) (hModes : ∀ j, (modes j).2.val ≠ 0)

local notation "Index" => δ ⊕ (Fin n × ℝ)
local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "Energy" => sourceTraceEnergy A B W g n hs X modes
local notation "Interval" => Icc (0 : ℝ) (huangMultiplierA b)

omit [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ] in
include hModes in
private theorem spectralEnergy_nonneg (t : Index) : 0 ≤ Energy t := by
  cases t with
  | inl j => exact sourceTraceEigenmode_energy_nonneg A B W g n hs X (modes j) (hModes j)
  | inr q => change 0 ≤ 1/4+q.2^2; positivity

private theorem spectralEnergy_measurable : Measurable (Energy : Index → ℝ) := by
  unfold sourceTraceEnergy
  exact Measurable.sumElim (measurable_of_countable _) (by fun_prop)

private def inverseSpectralCoordinate (t : Index) : Icc (0:ℝ) 1 :=
  ⟨(1 + Energy t)⁻¹, by
    have hOne : 1 ≤ 1 + Energy t :=
      le_add_of_nonneg_right (spectralEnergy_nonneg A B W g n hs X modes hModes t)
    exact ⟨inv_nonneg.mpr (zero_le_one.trans hOne),inv_le_one_of_one_le₀ hOne⟩⟩

private theorem inverseSpectralCoordinate_measurable :
    Measurable (inverseSpectralCoordinate A B W g n hs X modes hModes) :=
  (measurable_const.add (spectralEnergy_measurable A B W g n hs X modes)).inv.subtype_mk

omit [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ] in
private theorem resolventValue_inverseSpectralCoordinate (t : Index) :
    resolventValue (traceMovingMultiplier b)
        (inverseSpectralCoordinate A B W g n hs X modes hModes t).val =
      laplaceValue (traceMovingMultiplier b) (Energy t) := by
  have hPos : 0 < 1 + Energy t := by
    linarith only [spectralEnergy_nonneg A B W g n hs X modes hModes t]
  change resolventValue (traceMovingMultiplier b) ((1 + Energy t)⁻¹) = _
  rw [resolventValue,ite_eq_left (inv_pos.mpr hPos),inv_inv,add_sub_cancel_left]

private def bumpSpectralCoordinate (t : Index) : Interval :=
  ⟨laplaceValue (traceMovingMultiplier b) (Energy t), by
    simpa only [trace_moving_multiplier_endpoint] using
      (laplaceValue_range (traceMovingMultiplier b) (Energy t)
        (spectralEnergy_nonneg A B W g n hs X modes hModes t)).1⟩

private theorem bumpSpectralCoordinate_measurable :
    Measurable (bumpSpectralCoordinate A B W g n hs X modes b hModes) :=
  ((laplaceValue_continuous (traceMovingMultiplier b)).measurable.comp
    (spectralEnergy_measurable A B W g n hs X modes)).subtype_mk

variable (J : ActualPDE.L2Space (sourceLift W g n hs X).group →ₗᵢ[ℂ]
    Lp ℂ 2 (normalizedFullSpectralMeasure (δ := δ) n))
  (ξ : Set.Icc (0 : ℝ) (huangMultiplierA b) → ℝ) (hξ : Measurable ξ) (D : ℝ≥0)
  (hD : ∀ x : Set.Icc (0 : ℝ) (huangMultiplierA b), |ξ x| ≤ D)

local notation "Coordinate" => bumpSpectralCoordinate A B W g n hs X modes b hModes

/-- The exact bounded Borel test of the multiplier coordinate, transported
through the original complete normalized spectral coefficients. -/
def actualHuangBorelQuotientMultiplier : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area :=
  compressedSpectralL2Multiplier SpectralMeasure (ξ ∘ Coordinate)
    (hξ.comp (bumpSpectralCoordinate_measurable A B W g n hs X modes b hModes)) D
    (ae_of_all _ fun t => hD (Coordinate t)) (J.comp (U).symm.toLinearIsometry)

theorem actualHuangBorelQuotientMultiplier_sub
    (η : Interval → ℝ) (hη : Measurable η) (E : ℝ≥0) (hE : ∀ x, |η x| ≤ E)
    (φ : Interval → ℝ) (hφ : Measurable φ) (F : ℝ≥0) (hF : ∀ x, |φ x| ≤ F)
    (hSub : ∀ x, φ x = ξ x - η x) :
    actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J φ hφ F hF =
    actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD -
      actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J η hη E hE := by
  let hC := bumpSpectralCoordinate_measurable A B W g n hs X modes b hModes
  let Bξ := boundedSpectralL2Multiplier SpectralMeasure (ξ ∘ Coordinate) (hξ.comp hC) D
    (ae_of_all _ fun t => hD (Coordinate t))
  let Bη := boundedSpectralL2Multiplier SpectralMeasure (η ∘ Coordinate) (hη.comp hC) E
    (ae_of_all _ fun t => hE (Coordinate t))
  let Bφ := boundedSpectralL2Multiplier SpectralMeasure (φ ∘ Coordinate) (hφ.comp hC) F
    (ae_of_all _ fun t => hF (Coordinate t))
  let UJ := J.comp (U).symm.toLinearIsometry
  let R := UJ.toContinuousLinearMap.adjoint
  ext v : 1
  change R (Bφ (UJ v)) = R (Bξ (UJ v)) - R (Bη (UJ v))
  rw [← map_sub]
  congr 1
  apply Lp.ext
  filter_upwards [boundedSpectralL2Multiplier_ae SpectralMeasure (ξ ∘ Coordinate) (hξ.comp hC) D
    (ae_of_all _ fun t => hD (Coordinate t)) (UJ v),
    boundedSpectralL2Multiplier_ae SpectralMeasure (η ∘ Coordinate) (hη.comp hC) E
    (ae_of_all _ fun t => hE (Coordinate t)) (UJ v),
    boundedSpectralL2Multiplier_ae SpectralMeasure (φ ∘ Coordinate) (hφ.comp hC) F
    (ae_of_all _ fun t => hF (Coordinate t)) (UJ v),
    Lp.coeFn_sub (Bξ (UJ v)) (Bη (UJ v))] with t h1 h2 h3 h4
  change Bξ (UJ v) t = (ξ (Coordinate t) : ℂ) * UJ v t at h1
  change Bη (UJ v) t = (η (Coordinate t) : ℂ) * UJ v t at h2
  change Bφ (UJ v) t = (φ (Coordinate t) : ℂ) * UJ v t at h3
  change Bφ (UJ v) t = ((Bξ (UJ v) - Bη (UJ v) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) t
  rw [h3, h4, Pi.sub_apply, h1, h2, hSub, Complex.ofReal_sub, sub_mul]

theorem actualHuangBorelQuotientMultiplier_norm :
    ‖actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD‖ ≤ D :=
  compressedSpectralL2Multiplier_norm SpectralMeasure (ξ ∘ Coordinate)
    (hξ.comp (bumpSpectralCoordinate_measurable A B W g n hs X modes b hModes)) D
    (ae_of_all _ fun t => hD (Coordinate t)) (J.comp (U).symm.toLinearIsometry)

theorem actualHuangBorelQuotientMultiplier_quadratic (v : Lp ℂ 2 Area) :
    inner ℂ v (actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD v) =
      ((∫ t, ξ (Coordinate t) * ‖J ((U).symm v) t‖^2 ∂SpectralMeasure : ℝ) : ℂ) :=
  compressedSpectralL2Multiplier_quadratic SpectralMeasure (ξ ∘ Coordinate)
    (hξ.comp (bumpSpectralCoordinate_measurable A B W g n hs X modes b hModes)) D
    (ae_of_all _ fun t => hD (Coordinate t)) (J.comp (U).symm.toLinearIsometry) v

/-- The original physical coefficient image reduces arbitrary bounded
Borel tests of the multiplier. The conclusion is the actual spectral
action on every physical vector, with the original signed cusp measure. -/
theorem actualHuangBorelQuotientMultiplier_intertwines
    (hn : 1 ≤ n)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (v : Lp ℂ 2 Area) :
    ((J ((U).symm
        (actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD v)) :
        Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
      fun t => (ξ (Coordinate t) : ℂ) * J ((U).symm v) t := by
  let R := actualHuangNativeShiftedInverse A B W g n hs X hn
  let Rphys := (U).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (R.comp (U).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let JU := J.comp (U).symm.toLinearIsometry
  let s := inverseSpectralCoordinate A B W g n hs X modes hModes
  have hs' := inverseSpectralCoordinate_measurable A B W g n hs X modes hModes
  have hR' (v : Lp ℂ 2 Area) : ((JU (Rphys v) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
      =ᵐ[SpectralMeasure] fun t => ((s t).val : ℂ) * JU v t := by
    change ((J ((U).symm ((U) (R ((U).symm v)))) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
      =ᵐ[SpectralMeasure] fun t => ((s t).val : ℂ) * J ((U).symm v) t
    rw [(U).symm_apply_apply]
    exact hRcoeff ((U).symm v)
  let S : Icc (0 : ℝ) 1 → Interval := fun x =>
    ⟨resolventValue (traceMovingMultiplier b) x.val, by
      simpa only [trace_moving_multiplier_endpoint] using
        resolventValue_range (traceMovingMultiplier b) x.property⟩
  let f := ξ ∘ S
  have hS : Measurable S := ((resolventValue_continuous _).measurable.comp measurable_subtype_coe).subtype_mk
  have hf : Measurable f := hξ.comp hS
  have hF (x : Icc (0 : ℝ) 1) : |f x| ≤ D := hD (S x)
  have hId (t : Index) : f (s t) = ξ (Coordinate t) := by
    apply congrArg ξ
    apply Subtype.ext
    exact resolventValue_inverseSpectralCoordinate A B W g n hs X modes b hModes t
  let B₁ := boundedSpectralL2Multiplier SpectralMeasure (f ∘ s) (hf.comp hs') D
    (ae_of_all _ fun t => hF (s t))
  let B₂ := boundedSpectralL2Multiplier SpectralMeasure (ξ ∘ Coordinate)
    (hξ.comp (bumpSpectralCoordinate_measurable A B W g n hs X modes b hModes)) D
    (ae_of_all _ fun t => hD (Coordinate t))
  have hEq : B₁ = B₂ := by
    ext w : 1
    apply Lp.ext
    filter_upwards [boundedSpectralL2Multiplier_ae SpectralMeasure (f ∘ s) (hf.comp hs') D
      (ae_of_all _ fun t => hF (s t)) w,
      boundedSpectralL2Multiplier_ae SpectralMeasure (ξ ∘ Coordinate)
        (hξ.comp (bumpSpectralCoordinate_measurable A B W g n hs X modes b hModes)) D
        (ae_of_all _ fun t => hD (Coordinate t)) w] with t ht₁ ht₂
    change B₁ w t = B₂ w t
    rw [ht₁,ht₂]
    change ((f (s t) : ℝ) : ℂ) * w t = ((ξ (Coordinate t) : ℝ) : ℂ) * w t
    rw [hId t]
  have hInter := compressed_borel_multiplier_intertwines SpectralMeasure Rphys JU s hs' hR' f hf D hF v
  change JU (JU.toContinuousLinearMap.adjoint (B₁ (JU v))) = B₁ (JU v) at hInter
  rw [hEq] at hInter
  change ((JU (JU.toContinuousLinearMap.adjoint (B₂ (JU v))) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
    =ᵐ[SpectralMeasure] fun t => (ξ (Coordinate t) : ℂ) * JU v t
  rw [hInter]
  exact boundedSpectralL2Multiplier_ae SpectralMeasure (ξ ∘ Coordinate)
    (hξ.comp (bumpSpectralCoordinate_measurable A B W g n hs X modes b hModes)) D
    (ae_of_all _ fun t => hD (Coordinate t)) (JU v)

/-- Comparing the exact spectral quadratic forms identifies any continuous
test with the corresponding Borel coefficient multiplication. -/
theorem actualHuangBorelQuotientMultiplier_eq_native_cfc
    (hn : 1 ≤ n) (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hξψ : ∀ t : Interval, ξ t = ψ t.val)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t) :
    actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD =
      (U).conjStarAlgEquiv (cfc (p := IsSelfAdjoint) (ψ ∘ resolventValue (traceMovingMultiplier b))
        (actualHuangNativeShiftedInverse A B W g n hs X hn)) := by
  let R := actualHuangNativeShiftedInverse A B W g n hs X hn
  let f := ψ ∘ resolventValue (traceMovingMultiplier b)
  let s := inverseSpectralCoordinate A B W g n hs X modes hModes
  have hs' := inverseSpectralCoordinate_measurable A B W g n hs X modes hModes
  have hf : Continuous f := hψ.comp (resolventValue_continuous _)
  obtain ⟨hR,hRange⟩ := actualHuangNativeShiftedInverse_data A B W g n hs X hn
  symm
  unfold actualHuangBorelQuotientMultiplier
  apply compressedSpectralL2Multiplier_eq_of_quadratic
  intro v
  let z := (U).symm v
  change inner ℂ v ((U) (cfc (p := IsSelfAdjoint) f R z)) = _
  calc
    inner ℂ v ((U) (cfc (p := IsSelfAdjoint) f R z)) =
        inner ℂ z (cfc (p := IsSelfAdjoint) f R z) := by
      have he : (U) z = v := (U).apply_symm_apply v
      rw [← he]
      exact (U).inner_map_map z (cfc (p := IsSelfAdjoint) f R z)
    _ = ((∫ t, f (s t).val * ‖J z t‖^2 ∂SpectralMeasure : ℝ) : ℂ) :=
      quadratic_cfc_of_resolvent_spectral_coefficients SpectralMeasure R hR hRange J s hs'
        hRcoeff f hf z
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change ψ (resolventValue (traceMovingMultiplier b) (s t).val) * ‖J z t‖^2 =
          ξ (Coordinate t) * ‖J z t‖^2
        rw [hξψ, resolventValue_inverseSpectralCoordinate A B W g n hs X modes b hModes]
        rfl

/-- The Borel quotient representation agrees with the original continuous
polynomial calculus on the same operator. -/
theorem actualHuangBorelQuotientMultiplier_polynomial
    (hn : 1 ≤ n) (q : Polynomial ℝ) (hQ : ∀ t : Interval, ξ t = q.eval t.val)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t) :
    actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD =
      aeval (actualHuangBumpOperator A B W g n hs X hn b) q := by
  let R := actualHuangNativeShiftedInverse A B W g n hs X hn
  let F := resolventValue (traceMovingMultiplier b)
  let M := cfc (p := IsSelfAdjoint) F R
  let φ : (NativeL2 →L[ℂ] NativeL2) →ₐ[ℝ] (Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area) :=
    ((U).conjStarAlgEquiv.toAlgEquiv.restrictScalars ℝ).toAlgHom
  obtain ⟨hR,_⟩ := actualHuangNativeShiftedInverse_data A B W g n hs X hn
  have hEval : cfc (p := IsSelfAdjoint) (fun t => q.eval (F t)) R = aeval M q :=
    cfc_map_polynomial q F R hR (resolventValue_continuous _).continuousOn
  rw [actualHuangBorelQuotientMultiplier_eq_native_cfc A B W g n hs X modes b hModes
    J ξ hξ D hD hn (fun t => q.eval t) q.continuous hQ hRcoeff]
  change φ (cfc (p := IsSelfAdjoint) (fun t => q.eval (F t)) R) =
    aeval (actualHuangBumpOperator A B W g n hs X hn b) q
  rw [hEval, actualHuangBumpOperator, actualHuangContinuousOperator_native_cfc]
  change φ (aeval M q) = aeval (φ M) q
  rw [aeval_algHom_apply φ]
  rfl

/-- The original square-root operator is the square-root test of the
same multiplier, transported by the literal area isometry. -/
theorem actualHuangBumpSqrt_eq_cfc (hn : 1 ≤ n) :
    actualHuangBumpSqrt A B W g n hs X hn b =
      cfc Real.sqrt (actualHuangBumpOperator A B W g n hs X hn b) := by
  let R : NativeL2 →L[ℂ] NativeL2 := actualHuangNativeShiftedInverse A B W g n hs X hn
  let F := resolventValue (traceMovingMultiplier b)
  let M : NativeL2 →L[ℂ] NativeL2 := cfc (p := IsSelfAdjoint) F R
  let φ : (NativeL2 →L[ℂ] NativeL2) →⋆ₐ[ℂ] (Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area) :=
    (U).conjStarAlgEquiv.toStarAlgHom
  have hR := (actualHuangNativeShiftedInverse_data A B W g n hs X hn).1
  have hM : IsSelfAdjoint M := cfc_predicate F R
  have hφM : IsSelfAdjoint (φ M) := by
    change star (φ M) = φ M
    calc
      star (φ M) = φ (star M) := (map_star φ M).symm
      _ = φ M := congrArg φ hM.star_eq
  unfold actualHuangBumpSqrt actualHuangBumpOperator
  rw [actualHuangContinuousSqrt_native_cfc, actualHuangContinuousOperator_native_cfc]
  change φ (cfc (p := IsSelfAdjoint) (Real.sqrt ∘ F) R) = cfc Real.sqrt (φ M)
  rw [cfc_comp Real.sqrt F R hR Real.continuous_sqrt.continuousOn
    (resolventValue_continuous _).continuousOn]
  exact φ.map_cfc Real.sqrt M Real.continuous_sqrt.continuousOn
    (StarAlgEquiv.isometry (U).conjStarAlgEquiv).continuous hM hφM

/-- The square-root operator acts on the original normalized constant
by the square root of the same endpoint as the multiplier. -/
theorem actualHuangBumpSqrt_constant (hn : 1 ≤ n) :
    actualHuangBumpSqrt A B W g n hs X hn b (sourceNormalizedConstant A g n X) =
      (Real.sqrt (huangMultiplierA b) : ℂ) • sourceNormalizedConstant A g n X := by
  let M := actualHuangBumpOperator A B W g n hs X hn b
  let c := sourceNormalizedConstant A g n X
  have hM : IsSelfAdjoint M := (actualHuangBumpOperator_positive A B W g n hs X hn b).1
  have hmc : M c = (huangMultiplierA b : ℂ) • c := by
    simpa only [M, c, actualHuangBumpOperator, trace_moving_multiplier_endpoint] using
      actualHuangContinuousOperator_constant A B W g n hs X hn (traceMovingMultiplier b)
  rw [actualHuangBumpSqrt_eq_cfc A B W g n hs X b hn]
  exact selfAdjoint_cfc_apply_eigen M hM c (huangMultiplierA b) hmc Real.sqrt Real.continuous_sqrt
    (Real.hasDerivAt_sqrt (show huangMultiplierA b ≠ 0 from
      (zero_lt_one.trans (CriticalCountProof.bump_multiplier_gt_one b)).ne')).differentiableAt

/-- The literal square root intertwines the same actual coefficients
with the square root of the original scalar weight. -/
theorem actualHuangBumpSqrt_intertwines
    (hn : 1 ≤ n)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (v : Lp ℂ 2 Area) :
    ((J ((U).symm (actualHuangBumpSqrt A B W g n hs X hn b v)) :
        Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
      fun t => (Real.sqrt (Coordinate t).val : ℂ) * J ((U).symm v) t := by
  let f : Interval → ℝ := fun x => Real.sqrt x.val
  let d : ℝ≥0 := Real.toNNReal (Real.sqrt (huangMultiplierA b))
  have hf : Measurable f := Real.continuous_sqrt.measurable.comp measurable_subtype_coe
  have hd (t : Interval) : |f t| ≤ d := by
    dsimp only [f,d]
    rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt t.property.2
  have hV := actualHuangBorelQuotientMultiplier_eq_native_cfc A B W g n hs X modes b hModes
    J f hf d hd hn Real.sqrt Real.continuous_sqrt (fun _ => rfl) hRcoeff
  have hS : actualHuangBumpSqrt A B W g n hs X hn b =
      actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J f hf d hd := by
    rw [hV, actualHuangBumpSqrt, actualHuangContinuousSqrt_native_cfc]
    rfl
  rw [hS]
  exact actualHuangBorelQuotientMultiplier_intertwines A B W g n hs X modes b hModes
    J f hf d hd hn hRcoeff v

/-- The original square root commutes with the complement of the
globally normalized constant eigenvector. -/
theorem actualHuangBumpSqrt_commutes_constantComplement (hn : 1 ≤ n) :
    let R := actualHuangBumpSqrt A B W g n hs X hn b
    let c := sourceNormalizedConstant A g n X
    let Z : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area := 1 - InnerProductSpace.rankOne ℂ c c
    R.comp Z = Z.comp R := by
  dsimp only
  let R := actualHuangBumpSqrt A B W g n hs X hn b
  let c := sourceNormalizedConstant A g n X
  let m := (Real.sqrt (huangMultiplierA b) : ℂ)
  have hSelf : IsSelfAdjoint R := (actualHuangBumpOperator_positive A B W g n hs X hn b).2.2.2.1
  have hRc : R c = m • c := actualHuangBumpSqrt_constant A B W g n hs X b hn
  ext v : 1
  change R (v - inner ℂ c v • c) = R v - inner ℂ c (R v) • c
  have hInner : inner ℂ c (R v) = m * inner ℂ c v := by
    rw [← ContinuousLinearMap.adjoint_inner_left R,hSelf.adjoint_eq,hRc,inner_smul_left]
    exact congrArg (fun a : ℂ => a * inner ℂ c v) (Complex.conj_ofReal (Real.sqrt (huangMultiplierA b)))
  rw [hInner,map_sub,map_smul,hRc,smul_smul,mul_comm (inner ℂ c v)]

/-- The Borel function x times the quotient test is the actual
square-root sandwich of the bounded quotient multiplier. -/
theorem actualHuangBorelQuotientMultiplier_times_coordinate
    (hn : 1 ≤ n) (ψ : Interval → ℝ) (hψ : Measurable ψ)
    (Dψ : ℝ≥0) (hDψ : ∀ t : Interval, |ψ t| ≤ Dψ)
    (hMul : ∀ t : Interval, ψ t = t.val * ξ t)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t) :
    let R := actualHuangBumpSqrt A B W g n hs X hn b
    let V := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD
    actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ hψ Dψ hDψ = R.comp (V.comp R) := by
  dsimp only
  let R := actualHuangBumpSqrt A B W g n hs X hn b
  let V := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD
  let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ hψ Dψ hDψ
  ext v : 1
  apply J.injective.comp (U).symm.injective
  change J ((U).symm (M v)) = J ((U).symm (R (V (R v))))
  apply Lp.ext
  filter_upwards [
    actualHuangBorelQuotientMultiplier_intertwines A B W g n hs X modes b hModes
      J ψ hψ Dψ hDψ hn hRcoeff v,
    actualHuangBumpSqrt_intertwines A B W g n hs X modes b hModes J hn hRcoeff (V (R v)),
    actualHuangBorelQuotientMultiplier_intertwines A B W g n hs X modes b hModes
      J ξ hξ D hD hn hRcoeff (R v),
    actualHuangBumpSqrt_intertwines A B W g n hs X modes b hModes J hn hRcoeff v]
    with t hM hR hV hBase
  change J ((U).symm (M v)) t = J ((U).symm (R (V (R v)))) t
  rw [hM,hR,hV,hBase,hMul,Complex.ofReal_mul]
  have hsqrt : (Real.sqrt (Coordinate t).val : ℂ)^2 = ((Coordinate t).val : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Coordinate t).property.1]
  rw [← hsqrt]
  ring

/-- The original Borel quotient and its constant-removed compression both
have absolutely summable diagonals and trace-class rank-one expansions
at the same literal cutoff. The base trace is the positive linear test. -/
theorem actual_huang_borel_traces_from_base
    (hn : 1 ≤ n) (L : ℝ) (Q : ℕ) (hY : 1 ≤ truncationHeight L Q) {ι : Type*}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area))
    (hBase : let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
      let T := actualHuangPolynomial A B W g n hs X hn b 1
      HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i)))))
        ((actualTrace A B W g n hs X b Q 1 L : ℝ) : ℂ)) :
    let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
    let S := (actualHuangBumpSqrt A B W g n hs X hn b).comp χ
    let V := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD
    let Z : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area :=
      1 - InnerProductSpace.rankOne ℂ (sourceNormalizedConstant A g n X) (sourceNormalizedConstant A g n X)
    ∀ T ∈ ({V, V.comp Z} : Set (Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area)),
      let diagonal := fun i => inner ℂ (basis i) (S.adjoint (T (S (basis i))))
      let rankRows := fun i => InnerProductSpace.rankOne ℂ
        (S.adjoint (T (basis i))) (S.adjoint (basis i))
      Summable (fun i => ‖diagonal i‖) ∧
        |(∑' i, diagonal i).re| ≤ (D : ℝ) * actualTrace A B W g n hs X b Q 1 L ∧
        Summable (fun i => ‖rankRows i‖) ∧ HasSum rankRows (S.adjoint.comp (T.comp S)) ∧
        ‖∑' i, diagonal i‖ ≤ (D : ℝ) * actualTrace A B W g n hs X b Q 1 L := by
  dsimp only
  let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let S := (actualHuangBumpSqrt A B W g n hs X hn b).comp χ
  let V := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD
  let Z : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area :=
    1 - InnerProductSpace.rankOne ℂ (sourceNormalizedConstant A g n X) (sourceNormalizedConstant A g n X)
  intro T hT
  have hV := actualHuangBorelQuotientMultiplier_norm A B W g n hs X modes b hModes J ξ hξ D hD
  have hZ : ‖Z‖ ≤ 1 := source_constant_complement_opNorm_le_one A B g n X hs
  have hTnorm : ‖T‖ ≤ (D : ℝ) := by
    change T ∈ ({V, V.comp Z} : Set (Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area)) at hT
    rcases Set.mem_insert_iff.mp hT with he | he
    · rw [he]
      exact hV
    · rw [Set.mem_singleton_iff.mp he]
      exact (V.opNorm_comp_le Z).trans ((mul_le_mul hV hZ (norm_nonneg _) D.coe_nonneg).trans_eq (mul_one _))
  have hMass := actual_huang_cutoff_square_mass_hasSum A B W g n hs X hn b L Q hY basis hBase
  have hAbs := actual_truncation_bounded_multiplier_diagonal A B W g n hs X b L Q basis S T
    hMass.summable hMass.tsum_eq D hTnorm
  have hClass := actual_huang_truncation_rankOne_series A B W g n hs X hn b L Q hY basis T hBase
  exact ⟨hAbs.1,hAbs.2.2,hClass.1,hClass.2,(norm_tsum_le_tsum_norm hAbs.1).trans hAbs.2.1⟩

include hD in
private theorem bump_borel_product_bound (x : Interval) :
    |x.val * ξ x| ≤ ((Real.toNNReal (huangMultiplierA b) * D : ℝ≥0) : ℝ) := by
  have ha : 0 ≤ huangMultiplierA b := zero_le_one.trans (CriticalCountProof.bump_multiplier_gt_one b).le
  rw [abs_mul,abs_of_nonneg x.property.1,NNReal.coe_mul,Real.coe_toNNReal _ ha]
  exact mul_le_mul x.property.2 (hD x) (abs_nonneg _) ha

/-- The original bounded Borel trace inequality and trace class for the
full and constant-removed compressions. The positive linear mass is
derived from the same native Bruin expansion and coefficient pairing. -/
theorem actual_huang_borel_traces_of_native_bruin
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    {ι : Type*} (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let ψ := fun x : Interval => x.val * ξ x
    let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ
      (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
      (bump_borel_product_bound b ξ D hD)
    let c := sourceNormalizedConstant A g n X
    let Z : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area := 1 - InnerProductSpace.rankOne ℂ c c
    ∀ T ∈ ({χ.comp (M.comp χ), χ.comp (M.comp (Z.comp χ))} : Set (Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area)),
      let diagonal := fun i => inner ℂ (basis i) (T (basis i))
      Summable (fun i => ‖diagonal i‖) ∧
        ‖∑' i, diagonal i‖ ≤ (D : ℝ) * actualTrace A B W g n hs X b Q 1 L ∧
        ∃ f g : ι → Lp ℂ 2 Area,
          Summable (fun i => ‖InnerProductSpace.rankOne ℂ (f i) (g i)‖) ∧
          HasSum (fun i => InnerProductSpace.rankOne ℂ (f i) (g i)) T := by
  dsimp only
  let hY := truncationHeight_ge_one L Q hL
  let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let R := actualHuangBumpSqrt A B W g n hs X hn b
  let S := R.comp χ
  let V := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD
  let ψ := fun x : Interval => x.val * ξ x
  let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ
    (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
    (bump_borel_product_bound b ξ D hD)
  let c := sourceNormalizedConstant A g n X
  let Z : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area := 1 - InnerProductSpace.rankOne ℂ c c
  have hLinear := actual_huang_full_diagonal_of_native_bruin_pairing A B W g n hs X modes E u hE hn
    b 1 L Q hY hIdent hU hu hModes hBruin hBruin J hRcoeff hNative basis
  have hBound := actual_huang_borel_traces_from_base A B W g n hs X modes b hModes J ξ hξ D hD
    hn L Q hY basis hLinear
  have hM : M = R.comp (V.comp R) :=
    actualHuangBorelQuotientMultiplier_times_coordinate A B W g n hs X modes b hModes
      J ξ hξ D hD hn ψ (measurable_subtype_coe.mul hξ)
      (Real.toNNReal (huangMultiplierA b) * D) (bump_borel_product_bound b ξ D hD)
      (fun _ => rfl) hRcoeff
  have hRZ : R.comp Z = Z.comp R := actualHuangBumpSqrt_commutes_constantComplement A B W g n hs X b hn
  have hχ : IsSelfAdjoint χ := actualTruncationCutoff_selfAdjoint A B W g n hs X _ hY
  have hR : IsSelfAdjoint R := (actualHuangBumpOperator_positive A B W g n hs X hn b).2.2.2.1
  have hSadj : S.adjoint = χ.comp R := by
    change (R.comp χ).adjoint = _
    rw [ContinuousLinearMap.adjoint_comp,hχ.adjoint_eq,hR.adjoint_eq]
  have hFullOp : χ.comp (M.comp χ) = S.adjoint.comp (V.comp S) := by
    rw [hM,hSadj]
    rfl
  have hRemovedOp : χ.comp (M.comp (Z.comp χ)) = S.adjoint.comp ((V.comp Z).comp S) := by
    ext v : 1
    rw [hM,hSadj]
    change χ (R (V (R (Z (χ v))))) = χ (R (V (Z (R (χ v)))))
    have hh := congrArg (fun L : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area => L (χ v)) hRZ
    change R (Z (χ v)) = Z (R (χ v)) at hh
    rw [hh]
  intro T hT
  change T ∈ ({χ.comp (M.comp χ), χ.comp (M.comp (Z.comp χ))} : Set (Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area)) at hT
  have hChoice {F : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area} (hF : F ∈ ({V,V.comp Z} : Set (Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area))) :
      let A₀ := S.adjoint.comp (F.comp S)
      Summable (fun i => ‖inner ℂ (basis i) (A₀ (basis i))‖) ∧
        ‖∑' i, inner ℂ (basis i) (A₀ (basis i))‖ ≤ (D : ℝ) * actualTrace A B W g n hs X b Q 1 L ∧
        ∃ f g : ι → Lp ℂ 2 Area,
          Summable (fun i => ‖InnerProductSpace.rankOne ℂ (f i) (g i)‖) ∧
          HasSum (fun i => InnerProductSpace.rankOne ℂ (f i) (g i)) A₀ := by
    have hh := hBound F hF
    exact ⟨hh.1,hh.2.2.2.2,fun i => S.adjoint (F (basis i)),fun i => S.adjoint (basis i),
      hh.2.2.1,hh.2.2.2.1⟩
  rcases Set.mem_insert_iff.mp hT with ht | ht
  · rw [ht,hFullOp]
    exact hChoice (by simp)
  · rw [Set.mem_singleton_iff.mp ht,hRemovedOp]
    exact hChoice (by simp)

/-- The two actual Borel traces are independent of the Hilbert basis used to
compute their diagonals. Each absolute diagonal has the same trace and
satisfies the bound from the original positive base trace. -/
theorem actual_huang_borel_traces_basis_independent
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    {ι : Type*} (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let ψ := fun x : Interval => x.val * ξ x
    let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ
      (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
      (bump_borel_product_bound b ξ D hD)
    let c := sourceNormalizedConstant A g n X
    let Z : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area := 1 - InnerProductSpace.rankOne ℂ c c
    ∀ T ∈ ({χ.comp (M.comp χ), χ.comp (M.comp (Z.comp χ))} : Set (Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area)),
      ∃ tr : ℂ, ‖tr‖ ≤ (D : ℝ) * actualTrace A B W g n hs X b Q 1 L ∧
        ∀ {κ : Type*} (e : HilbertBasis κ ℂ (Lp ℂ 2 Area)),
          Summable (fun j => ‖inner ℂ (e j) (T (e j))‖) ∧
          HasSum (fun j => inner ℂ (e j) (T (e j))) tr := by
  dsimp only
  intro T hT
  obtain ⟨_, hBound, f, g', hRows, hSum⟩ :=
    actual_huang_borel_traces_of_native_bruin A B W g n hs X modes b hModes J ξ hξ D hD
      hn L hL Q E u hE hIdent hU hu hBruin hRcoeff hNative basis T hT
  let tr := ∑' i, inner ℂ (g' i) (f i)
  have hTrace := (rankOne_series_diagonal_trace f g' T hRows hSum basis).2.tsum_eq
  refine ⟨tr, ?_, fun e => rankOne_series_diagonal_trace f g' T hRows hSum e⟩
  dsimp [tr]
  rw [← hTrace]
  exact hBound

include hModes in
/-- The original Laplacian eigenspace projection selects exactly the
coefficients at its energy, with all multiplicities in that fibre. -/
theorem actual_energy_projection_native_coefficients
    (hn : 1 ≤ n)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (ell : ℝ) (hell : 0 ≤ ell) :
    let C := (W.typeData g n hs).sourceCusps X
    let _ := C.discrete
    let _ := C.free
    let _ : IsFiniteMeasure (ActualPDE.surfaceArea Γ) :=
      ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area Surface (hc g n X) C.lift)⟩
    let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
    let K := PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) ell
    let _ : FiniteDimensional ℂ K := ActualOperator.finite_area_eigenspaces Γ hG ell
    ∀ v : NativeL2,
      ((J (K.starProjection v) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => if Energy t = ell then J v t else 0 := by
  dsimp only
  let C := (W.typeData g n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea Γ) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area Surface (hc g n X) C.lift)⟩
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  let K := PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) ell
  let _ : FiniteDimensional ℂ K := ActualOperator.finite_area_eigenspaces Γ hG ell
  let _ : CompleteSpace K := FiniteDimensional.complete ℂ K
  let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  intro v
  let R := actualHuangNativeShiftedInverse A B W g n hs X hn
  let s := inverseSpectralCoordinate A B W g n hs X modes hModes
  let r : ℝ := (1 + ell)⁻¹
  have hs' := inverseSpectralCoordinate_measurable A B W g n hs X modes hModes
  have hK (w : NativeL2) : w ∈ K ↔ R w = (r : ℂ) • w :=
    (actualHuangNativeShiftedInverse_eigenspace_iff A B W g n hs X hn ell hell w).symm
  have hV := spectral_coefficients_starProjection_of_eigenspace SpectralMeasure R J s hs'
    hRcoeff r K hK v
  filter_upwards [hV] with t ht
  change J (K.starProjection v) t = if Energy t = ell then J v t else 0
  have hEq : (s t).val = r ↔ Energy t = ell := by
    change (1 + Energy t)⁻¹ = (1 + ell)⁻¹ ↔ Energy t = ell
    constructor
    · intro h
      have hi := congrArg (fun x : ℝ => x⁻¹) h
      simpa only [inv_inv, add_left_cancel_iff] using hi
    · intro h
      rw [h]
  exact ht.trans (if_congr hEq (by rfl) (by rfl))

include hModes in
/-- The normalized constant projection is exactly the zero-energy
projection in the original coefficient transform. -/
theorem actual_zeroEnergy_projection_native_coefficients
    (hn : 1 ≤ n)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (v : Lp ℂ 2 Area) :
    let c := sourceNormalizedConstant A g n X
    ((J ((U).symm (InnerProductSpace.rankOne ℂ c c v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
      =ᵐ[SpectralMeasure] fun t => if Energy t = 0 then J ((U).symm v) t else 0 := by
  dsimp only
  let R := actualHuangNativeShiftedInverse A B W g n hs X hn
  let Rphys := (U).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (R.comp (U).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let JU := J.comp (U).symm.toLinearIsometry
  let s := inverseSpectralCoordinate A B W g n hs X modes hModes
  let c := sourceNormalizedConstant A g n X
  have hs' := inverseSpectralCoordinate_measurable A B W g n hs X modes hModes
  have hR' (v : Lp ℂ 2 Area) : (JU (Rphys v) : Index → ℂ)
      =ᵐ[SpectralMeasure] fun t => ((s t).val : ℂ) * JU v t := by
    change (J ((U).symm ((U) (R ((U).symm v)))) : Index → ℂ)
      =ᵐ[SpectralMeasure] fun t => ((s t).val : ℂ) * J ((U).symm v) t
    rw [(U).symm_apply_apply]
    exact hRcoeff ((U).symm v)
  have hFixed (w : Lp ℂ 2 Area) : Rphys w = w ↔ ∃ a : ℂ, w = a • c := by
    have h := actualHuangNativeShiftedInverse_fixed_constant A B W g n hs X hn ((U).symm w)
    have he : Rphys w = w ↔ R ((U).symm w) = (U).symm w := by
      change (U) (R ((U).symm w)) = w ↔ _
      exact ⟨fun e => (U).injective (e.trans ((U).apply_symm_apply w).symm),
        fun e => by rw [e,(U).apply_symm_apply]⟩
    change R ((U).symm w) = (U).symm w ↔ ∃ a : ℂ, (U) ((U).symm w) = a • c at h
    exact he.trans (by simpa only [(U).apply_symm_apply] using h)
  have hCoeff := spectral_coefficients_rankOne_of_fixed_space SpectralMeasure Rphys JU s hs' hR'
    c (sourceNormalizedConstant_norm A B g n X hs) hFixed v
  filter_upwards [hCoeff] with t ht
  change JU (InnerProductSpace.rankOne ℂ c c v) t = _
  rw [ht]
  have hAt : (s t).val = 1 ↔ Energy t = 0 := by
    change (1 + Energy t)⁻¹ = 1 ↔ Energy t = 0
    constructor
    · intro he
      have hi := congrArg (fun x : ℝ => x⁻¹) he
      simp only [inv_inv, inv_one] at hi
      linarith only [hi]
    · intro he
      rw [he, add_zero, inv_one]
  exact if_congr hAt (by rfl) (by rfl)

private def borelTraceEndpoint (b : HuangBump) : Icc 0 (huangMultiplierA b) :=
  ⟨huangMultiplierA b, (zero_le_one.trans (CriticalCountProof.bump_multiplier_gt_one b).le), le_rfl⟩

/-- Every bounded Borel test acts on the original normalized constant by
its value at the upper endpoint, including discontinuous tests there. -/
theorem actualHuangBorelQuotientMultiplier_constant (hn : 1 ≤ n)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t) :
    let V := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD
    let c := sourceNormalizedConstant A g n X
    V c = (ξ (borelTraceEndpoint b) : ℂ) • c := by
  dsimp only
  let R := actualHuangBumpSqrt A B W g n hs X hn b
  let V := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ξ hξ D hD
  let c := sourceNormalizedConstant A g n X
  let a := borelTraceEndpoint b
  let JU := J.comp (U).symm.toLinearIsometry
  have hR : R c = (Real.sqrt a.val : ℂ) • c :=
    actualHuangBumpSqrt_constant A B W g n hs X b hn
  have hJC : JU (R c) = (Real.sqrt a.val : ℂ) • JU c := by
    rw [hR, JU.map_smul]
  have hS := actualHuangBumpSqrt_intertwines A B W g n hs X modes b hModes J hn hRcoeff c
  change (JU (R c) : Index → ℂ) =ᵐ[SpectralMeasure]
    fun t => (Real.sqrt (Coordinate t).val : ℂ) * JU c t at hS
  have hAt : (JU (R c) : Index → ℂ) =ᵐ[SpectralMeasure]
      fun t => (Real.sqrt a.val : ℂ) * JU c t := by
    rw [hJC]
    exact Lp.coeFn_smul _ _
  have hV := actualHuangBorelQuotientMultiplier_intertwines A B W g n hs X modes b hModes
    J ξ hξ D hD hn hRcoeff c
  change (JU (V c) : Index → ℂ) =ᵐ[SpectralMeasure] fun t => (ξ (Coordinate t) : ℂ) * JU c t at hV
  apply JU.injective
  change JU (V c) = JU ((ξ a : ℂ) • c)
  rw [JU.map_smul]
  apply Lp.ext
  filter_upwards [hS, hAt, hV, Lp.coeFn_smul (ξ a : ℂ) (JU c)] with t hS hAt hV hScalar
  change JU (V c) t = (((ξ a : ℂ) • JU c : Lp ℂ 2 SpectralMeasure) : Index → ℂ) t
  rw [hV, hScalar]
  change (ξ (Coordinate t) : ℂ) * JU c t = (ξ a : ℂ) * JU c t
  by_cases hz : JU c t = 0
  · rw [hz, mul_zero, mul_zero]
  have hRoot : Real.sqrt (Coordinate t).val = Real.sqrt a.val :=
    Complex.ofReal_injective (mul_right_cancel₀ hz (hS.symm.trans hAt))
  have hEq : Coordinate t = a := by
    apply Subtype.ext
    calc
      _ = (Real.sqrt (Coordinate t).val)^2 := (Real.sq_sqrt (Coordinate t).property.1).symm
      _ = (Real.sqrt a.val)^2 := by rw [hRoot]
      _ = a.val := Real.sq_sqrt a.property.1
  rw [hEq]

/-- The actual Borel spectral integral on the same native discrete and
Eisenstein columns. The positive linear test supplies an integrable
majorant on the original physical cutoff. -/
theorem actual_huang_borel_full_diagonal_of_native_bruin
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let ψ := fun x : Interval => x.val * ξ x
    let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ
      (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
      (bump_borel_product_bound b ξ D hD)
    let Col := sourceTraceColumn A B W g n hs X modes E hE Y hY
    let f := fun t => ψ (Coordinate t) * ‖Col t‖^2
    Integrable f SpectralMeasure ∧
    HasSum (fun i => inner ℂ (basis i) (χ (M (χ (basis i)))))
      (((∑' j : δ, f (Sum.inl j)) +
        (1 / (4 * Real.pi)) * ∑ j : Fin n, ∫ r : ℝ, f (Sum.inr (j,r))) : ℝ) := by
  dsimp only
  let hY := truncationHeight_ge_one L Q hL
  let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let ψ := fun x : Interval => x.val * ξ x
  let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ
    (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
    (bump_borel_product_bound b ξ D hD)
  let C := sourceTraceColumn A B W g n hs X modes E hE (truncationHeight L Q) hY
  let μ := SpectralMeasure
  let hWeight : Measurable (ψ ∘ Coordinate) :=
    (measurable_subtype_coe.mul hξ).comp (bumpSpectralCoordinate_measurable A B W g n hs X modes b hModes)
  have hCol := sourceTraceColumn_aestronglyMeasurable A B W g n hs X E hIdent hE modes
    (truncationHeight L Q) hY
  have hBase := (actual_original_polynomial_spectral_readout A B W g n hs X modes E u b L Q 1
    hE hY hIdent hU hu hModes hBruin hBruin).1
  have hWeightOne (t : Index) :
      sourceTracePolynomialWeight A B W g n hs X modes b 1 t = (Coordinate t).val := by
    simp only [sourceTracePolynomialWeight, mul_one, Polynomial.eval_X]
    rfl
  have hNorm (t : Index) : |ψ (Coordinate t)| ≤ (D : ℝ) * (Coordinate t).val := by
    rw [show ψ (Coordinate t) = (Coordinate t).val * ξ (Coordinate t) from rfl,
      abs_mul, abs_of_nonneg (Coordinate t).property.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD (Coordinate t)) (Coordinate t).property.1
  have hMass : Integrable (fun t => |ψ (Coordinate t)| * ‖C t‖^2) μ := by
    refine (hBase.const_mul (D : ℝ)).mono' (hWeight.abs.aestronglyMeasurable.mul (hCol.norm.pow 2))
      (ae_of_all _ fun t => ?_)
    change ‖|ψ (Coordinate t)| * ‖C t‖^2‖ ≤ (D : ℝ) *
      (sourceTracePolynomialWeight A B W g n hs X modes b 1 t * ‖C t‖^2)
    rw [hWeightOne, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hNorm t) (sq_nonneg _)
  have hSigned : Integrable (fun t => ψ (Coordinate t) * ‖C t‖^2) μ := by
    refine hMass.mono' (hWeight.aestronglyMeasurable.mul (hCol.norm.pow 2))
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖C t‖)]
  have hSum := (hasSum_weighted_spatial_parseval basis μ C (ψ ∘ Coordinate) hCol
    hWeight.aestronglyMeasurable hMass).mapL Complex.ofRealCLM
  have hCoeffs := (nativeBruinResolventCoefficients_of_native_pairing A B W g n hs X modes E u hE
    (truncationHeight L Q) hY hn J hu hRcoeff hNative).2
  have hχ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (actualTruncationCutoff_selfAdjoint A B W g n hs X (truncationHeight L Q) hY)
  have hQuad (v : Lp ℂ 2 Area) : inner ℂ v (χ (M (χ v))) =
      ((∫ t, ψ (Coordinate t) * ‖inner ℂ (C t) v‖^2 ∂μ : ℝ) : ℂ) := by
    calc
      _ = inner ℂ (χ v) (M (χ v)) := (hχ v (M (χ v))).symm
      _ = ((∫ t, ψ (Coordinate t) * ‖J ((U).symm (χ v)) t‖^2 ∂μ : ℝ) : ℂ) :=
        actualHuangBorelQuotientMultiplier_quadratic A B W g n hs X modes b hModes J ψ
          (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
          (bump_borel_product_bound b ξ D hD) (χ v)
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hCoeffs v] with t ht
        change J ((U).symm (χ v)) t = inner ℂ (C t) v at ht
        rw [ht]
  refine ⟨hSigned, ?_⟩
  rw [← integral_full_spectral_measure (n := n) _ hSigned]
  change HasSum (fun i => inner ℂ (basis i) (χ (M (χ (basis i)))))
    ((∫ t, ψ (Coordinate t) * ‖C t‖^2 ∂μ : ℝ) : ℂ)
  simpa only [hQuad, Complex.ofRealCLM_apply, Function.comp_apply] using hSum

/-- The Borel spectral readout after subtraction of the original constant.
The exact correction uses its retained area fraction at the same cutoff. -/
theorem actual_huang_borel_removed_diagonal_of_native_bruin
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let ψ := fun x : Interval => x.val * ξ x
    let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ
      (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
      (bump_borel_product_bound b ξ D hD)
    let Col := sourceTraceColumn A B W g n hs X modes E hE Y hY
    let f := fun t => ψ (Coordinate t) * ‖Col t‖^2
    let c := sourceNormalizedConstant A g n X
    let Z : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area := 1 - InnerProductSpace.rankOne ℂ c c
    let tr := (∑' j : δ, f (Sum.inl j)) +
      (1 / (4 * Real.pi)) * ∑ j : Fin n, ∫ r : ℝ, f (Sum.inr (j,r))
    Integrable f SpectralMeasure ∧
      HasSum (fun i => inner ℂ (basis i) (χ (M (Z (χ (basis i))))))
        ((tr - ψ (borelTraceEndpoint b) * (1 - (n : ℝ) / (surfaceArea g n * Y)) : ℝ) : ℂ) := by
  dsimp only
  obtain ⟨hI, hFull⟩ :=
    actual_huang_borel_full_diagonal_of_native_bruin A B W g n hs X modes b hModes J ξ hξ D hD
      hn L hL Q E u hE hIdent hU hu hBruin hRcoeff hNative basis
  refine ⟨hI, ?_⟩
  let ψ := fun x : Interval => x.val * ξ x
  let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ
    (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
    (bump_borel_product_bound b ξ D hD)
  have hEig := actualHuangBorelQuotientMultiplier_constant A B W g n hs X modes b hModes J ψ
    (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
    (bump_borel_product_bound b ξ D hD) hn hRcoeff
  exact actual_constant_removed_diagonal_of_full A B W g n hs X L Q hL
    (truncationHeight_ge_one L Q hL) basis M _ (ψ (borelTraceEndpoint b)) hEig hFull

include hξ hD in
/-- The original deterministic comparison used for compact smooth spectral
tests. The quotient uniform error multiplies the same positive trace, with
the normalized constant removed on both sides. -/
theorem actual_huang_removed_trace_polynomial_approximation
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (q : Polynomial ℝ) (err : ℝ≥0) (hErr : ∀ x : Interval, |q.eval x.val - ξ x| ≤ err)
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b q)
    (hBase : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let ψ := fun x : Interval => x.val * ξ x
    let Col := sourceTraceColumn A B W g n hs X modes E hE Y hY
    let f := fun t => ψ (Coordinate t) * ‖Col t‖^2
    let tr := (∑' j : δ, f (Sum.inl j)) +
      (1 / (4 * Real.pi)) * ∑ j : Fin n, ∫ r : ℝ, f (Sum.inr (j,r))
    let trψ := tr - ψ (borelTraceEndpoint b) * (1 - (n : ℝ) / (surfaceArea g n * Y))
    |actualRemovedTrace A B W g n hs X b Q q L - trψ| ≤
      (err : ℝ) * actualTrace A B W g n hs X b Q 1 L := by
  dsimp only
  let hY := truncationHeight_ge_one L Q hL
  let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let c := sourceNormalizedConstant A g n X
  let Z : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area := 1 - InnerProductSpace.rankOne ℂ c c
  let ψ := fun x : Interval => x.val * ξ x
  let η := fun x : Interval => q.eval x.val - ξ x
  let p := fun x : Interval => q.eval x.val
  let ψq := fun x : Interval => x.val * p x
  let ψη := fun x : Interval => x.val * η x
  have hp : Measurable p := q.continuous.measurable.comp measurable_subtype_coe
  have hη : Measurable η := hp.sub hξ
  have hpD (x : Interval) : |p x| ≤ (D + err : ℝ≥0) := by
    change |q.eval x.val| ≤ ↑(D + err)
    calc
      _ = |ξ x + (q.eval x.val - ξ x)| := by rw [add_sub_cancel]
      _ ≤ |ξ x| + |q.eval x.val - ξ x| := abs_add_le _ _
      _ ≤ _ := add_le_add (hD x) (hErr x)
  let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ
    (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
    (bump_borel_product_bound b ξ D hD)
  let Mq := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψq
    (measurable_subtype_coe.mul hp) (Real.toNNReal (huangMultiplierA b) * (D + err))
    (bump_borel_product_bound b p (D + err) hpD)
  let Mη := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψη
    (measurable_subtype_coe.mul hη) (Real.toNNReal (huangMultiplierA b) * err)
    (bump_borel_product_bound b η err hErr)
  let T := actualHuangPolynomial A B W g n hs X hn b q
  have hT : Mq = T := by
    unfold Mq T actualHuangPolynomial
    apply actualHuangBorelQuotientMultiplier_polynomial A B W g n hs X modes b hModes
      J ψq (measurable_subtype_coe.mul hp) (Real.toNNReal (huangMultiplierA b) * (D + err))
      (bump_borel_product_bound b p (D + err) hpD) hn (Polynomial.X * q) _ hRcoeff
    intro x
    simp only [ψq, p, Polynomial.eval_mul, Polynomial.eval_X]
  have hDiff : Mη = T - M := by
    rw [← hT]
    apply actualHuangBorelQuotientMultiplier_sub A B W g n hs X modes b hModes
      J ψq (measurable_subtype_coe.mul hp) (Real.toNNReal (huangMultiplierA b) * (D + err))
      (bump_borel_product_bound b p (D + err) hpD)
      ψ (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
      (bump_borel_product_bound b ξ D hD)
      ψη (measurable_subtype_coe.mul hη) (Real.toNNReal (huangMultiplierA b) * err)
      (bump_borel_product_bound b η err hErr)
    intro x
    exact mul_sub x.val (p x) (ξ x)
  have hQsum := actual_huang_full_diagonal_of_native_bruin_pairing A B W g n hs X modes E u hE
    hn b q L Q hY hIdent hU hu hModes hBruin hBase J hRcoeff hNative basis
  have hPolynomial := actual_huang_removed_polynomial_diagonal A B W g n hs X hn b L Q q hL hY
    basis hQsum
  have hBorel := (actual_huang_borel_removed_diagonal_of_native_bruin A B W g n hs X modes b hModes
    J ξ hξ D hD hn L hL Q E u hE hIdent hU hu hBase hRcoeff hNative basis).2
  have hForall := actual_huang_borel_traces_of_native_bruin A B W g n hs X modes b hModes
    J η hη err hErr hn L hL Q E u hE hIdent hU hu hBase hRcoeff hNative basis
  let trψ := (((∑' j : δ, ψ (Coordinate (Sum.inl j)) *
      ‖sourceTraceColumn A B W g n hs X modes E hE (truncationHeight L Q) hY (Sum.inl j)‖^2) +
      (1 / (4 * Real.pi)) * ∑ j : Fin n, ∫ r : ℝ, ψ (Coordinate (Sum.inr (j,r))) *
      ‖sourceTraceColumn A B W g n hs X modes E hE (truncationHeight L Q) hY (Sum.inr (j,r))‖^2) -
      ψ (borelTraceEndpoint b) * (1 - (n : ℝ) / (surfaceArea g n * truncationHeight L Q)))
  let Tη := χ.comp (Mη.comp (Z.comp χ))
  have hBound := (hForall Tη (Set.mem_insert_of_mem _ (Set.mem_singleton _))).2.1
  have hSum : HasSum (fun i => inner ℂ (basis i) (Tη (basis i)))
      ((actualRemovedTrace A B W g n hs X b Q q L - trψ : ℝ) : ℂ) := by
    dsimp only at hPolynomial hBorel
    have h := hPolynomial.sub hBorel
    rw [Complex.ofReal_sub]
    convert h using 1
    funext i
    change inner ℂ (basis i) (χ (Mη (Z (χ (basis i))))) =
      inner ℂ (basis i) (χ (T (Z (χ (basis i))))) - inner ℂ (basis i) (χ (M (Z (χ (basis i)))))
    rw [hDiff, sub_apply, map_sub, inner_sub_right]
  dsimp only at hBound
  rw [hSum.tsum_eq, Complex.norm_real, Real.norm_eq_abs] at hBound
  exact hBound

include hModes in
/-- The cut trace of a projection with the native coefficient indicator.
The original positive linear weight dominates the fibre integral. -/
private theorem hasSum_native_spectral_fibre_cut_diagonal
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    (ell : ℝ) (hEll : 1 ≤ laplaceValue (traceMovingMultiplier b) ell)
    (P₀ : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area)
    (hPcoeff : ∀ v : Lp ℂ 2 Area,
      ((J ((U).symm (P₀ v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => if Energy t = ell then J ((U).symm v) t else 0)
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let C := sourceTraceColumn A B W g n hs X modes E hE Y hY
    let w := fun t : Index => if Energy t = ell then (1 : ℝ) else 0
    Integrable (fun t => w t * ‖C t‖^2) SpectralMeasure ∧
      HasSum (fun i => inner ℂ (basis i) (χ (P₀ (χ (basis i)))))
        ((∫ t, w t * ‖C t‖^2 ∂SpectralMeasure : ℝ) : ℂ) := by
  dsimp only
  let hY := truncationHeight_ge_one L Q hL
  let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let C := sourceTraceColumn A B W g n hs X modes E hE (truncationHeight L Q) hY
  let w := fun t : Index => if Energy t = ell then (1 : ℝ) else 0
  let μ := SpectralMeasure
  have hW : Measurable w := Measurable.ite
    (measurableSet_eq_fun (spectralEnergy_measurable A B W g n hs X modes) (measurable_const (a := ell)))
    measurable_const measurable_const
  have hCol := sourceTraceColumn_aestronglyMeasurable A B W g n hs X E hIdent hE modes
    (truncationHeight L Q) hY
  have hBase := (actual_original_polynomial_spectral_readout A B W g n hs X modes E u b L Q 1
    hE hY hIdent hU hu hModes hBruin hBruin).1
  have hW₀ (t : Index) : 0 ≤ w t := by unfold w; split <;> norm_num
  have hWle (t : Index) : w t ≤ sourceTracePolynomialWeight A B W g n hs X modes b 1 t := by
    change w t ≤ (Polynomial.X * 1).eval (laplaceValue (traceMovingMultiplier b) (Energy t))
    rw [mul_one, Polynomial.eval_X]
    by_cases ht : Energy t = ell
    · rw [show w t = 1 from ite_eq_left ht, ht]
      exact hEll
    · rw [show w t = 0 from ite_eq_right ht]
      exact (Coordinate t).property.1
  have hMass : Integrable (fun t => w t * ‖C t‖^2) μ :=
    hBase.mono' (hW.aestronglyMeasurable.mul (hCol.norm.pow 2)) (ae_of_all _ fun t => by
      change ‖w t * ‖C t‖^2‖ ≤ sourceTracePolynomialWeight A B W g n hs X modes b 1 t * ‖C t‖^2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW₀ t) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hWle t) (sq_nonneg _))
  have hAbs : Integrable (fun t => |w t| * ‖C t‖^2) μ := by
    simpa only [abs_of_nonneg (hW₀ _)] using hMass
  have hSum := (hasSum_weighted_spatial_parseval basis μ C w hCol
    hW.aestronglyMeasurable hAbs).mapL Complex.ofRealCLM
  have hCoeffs := (nativeBruinResolventCoefficients_of_native_pairing A B W g n hs X modes E u hE
    (truncationHeight L Q) hY hn J hu hRcoeff hNative).2
  have hχ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (actualTruncationCutoff_selfAdjoint A B W g n hs X (truncationHeight L Q) hY)
  let JU := J.comp (U).symm.toLinearIsometry
  have hQuad (v : Lp ℂ 2 Area) : inner ℂ v (χ (P₀ (χ v))) =
      ((∫ t, w t * ‖inner ℂ (C t) v‖^2 ∂μ : ℝ) : ℂ) := by
    have he : inner ℂ v (χ (P₀ (χ v))) = inner ℂ (χ v) (P₀ (χ v)) :=
      (hχ v (P₀ (χ v))).symm
    rw [he, ← JU.inner_map_map, L2.inner_def,
      ← integral_complex_ofReal (μ := μ) (f := fun t => w t * ‖inner ℂ (C t) v‖ ^ 2)]
    apply integral_congr_ae
    filter_upwards [hPcoeff (χ v),hCoeffs v] with t hp hc
    change JU (P₀ (χ v)) t = (if Energy t = ell then JU (χ v) t else 0) at hp
    change JU (χ v) t = inner ℂ (C t) v at hc
    rw [RCLike.inner_apply, hp, hc]
    by_cases ht : Energy t = ell
    · rw [ite_eq_left ht, show w t = 1 from ite_eq_left ht, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · rw [ite_eq_right ht, show w t = 0 from ite_eq_right ht, zero_mul, zero_mul, Complex.ofReal_zero]
  have hS : HasSum (fun i => inner ℂ (basis i) (χ (P₀ (χ (basis i)))))
      ((∫ t, w t * ‖C t‖^2 ∂μ : ℝ) : ℂ) := by
    simpa only [hQuad, Complex.ofRealCLM_apply, Function.comp_apply] using hSum
  exact ⟨hMass,hS⟩

include hModes in
/-- The zero-energy spectral mass on the physical cut is precisely the
retained area fraction of the normalized constant. -/
theorem actual_zeroEnergy_spectral_mass_on_cut
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let C := sourceTraceColumn A B W g n hs X modes E hE Y hY
    let w := fun t : Index => if Energy t = 0 then (1 : ℝ) else 0
    Integrable (fun t => w t * ‖C t‖^2) SpectralMeasure ∧
      (∫ t, w t * ‖C t‖^2 ∂SpectralMeasure) = 1 - (n : ℝ) / (surfaceArea g n * Y) := by
  dsimp only
  let hY := truncationHeight_ge_one L Q hL
  let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let uCut := truncationConstantVector A B W g n hs X L Q hL
  let c := sourceNormalizedConstant A g n X
  let P₀ := InnerProductSpace.rankOne ℂ c c
  have hVal : 1 ≤ laplaceValue (traceMovingMultiplier b) 0 := by
    rw [laplaceValue_zero, trace_moving_multiplier_endpoint]
    exact (CriticalCountProof.bump_multiplier_gt_one b).le
  obtain ⟨hMass,hS⟩ := hasSum_native_spectral_fibre_cut_diagonal
    A B W g n hs X modes b hModes J hn L hL Q E u hE hIdent hU hu hBruin hRcoeff hNative
    0 hVal P₀
    (actual_zeroEnergy_projection_native_coefficients A B W g n hs X modes hModes J hn hRcoeff)
    basis
  have hProj (v : Lp ℂ 2 Area) : χ (P₀ (χ v)) =
      InnerProductSpace.rankOne ℂ uCut uCut v :=
    congrArg (fun T : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area => T v)
      (actual_truncation_constant_projection_operator A B W g n hs X L Q hL hY)
  have hConst := actual_truncation_constant_projection_trace A B W g n hs X L Q hL basis 1
  have hK : HasSum (fun i => inner ℂ (basis i) (χ (P₀ (χ (basis i)))))
      ((1 - (n : ℝ) / (surfaceArea g n * truncationHeight L Q) : ℝ) : ℂ) := by
    simpa only [hProj, one_mul, Complex.ofReal_one, one_smul] using hConst
  exact ⟨hMass, Complex.ofReal_injective (hS.unique hK)⟩

include hModes in
/-- At any subquarter energy, the native cut coefficient mass is the
sum of retained masses in any orthonormal basis of the actual eigenspace. -/
theorem actual_energy_spectral_mass_on_cut
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    (ell : ℝ) (hell : 0 ≤ ell) (hquarter : ell < 1/4)
    {ι κ : Type*} [Countable ι] [Fintype κ] (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let C := sourceTraceColumn A B W g n hs X modes E hE Y hY
    let Cusp := (W.typeData g n hs).sourceCusps X
    let _ := Cusp.discrete
    let _ := Cusp.free
    let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
    let K := PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) ell
    ∀ eigenBasis : OrthonormalBasis κ ℂ K,
      let w := fun t : Index => if Energy t = ell then (1 : ℝ) else 0
      Integrable (fun t => w t * ‖C t‖^2) SpectralMeasure ∧
        (∫ t, w t * ‖C t‖^2 ∂SpectralMeasure) =
          ∑ j : κ, ‖χ ((U) (eigenBasis j : NativeL2))‖^2 := by
  dsimp only
  let Cusp := (W.typeData g n hs).sourceCusps X
  let := Cusp.discrete
  let := Cusp.free
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea Γ) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area Surface (hc g n X) Cusp.lift)⟩
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  let K := PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) ell
  let _ : FiniteDimensional ℂ K := ActualOperator.finite_area_eigenspaces Γ hG ell
  let _ : CompleteSpace K := FiniteDimensional.complete ℂ K
  let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  intro eb
  let hY := truncationHeight_ge_one L Q hL
  let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let P := (U).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (K.starProjection.comp (U).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let v (j : κ) := χ ((U) (eb j : NativeL2))
  have hVal : 1 ≤ laplaceValue (traceMovingMultiplier b) ell := by
    rw [laplaceValue, laplaceParameter_of_le ell hquarter.le,
      WP.V5.Spectral.ActualMovingTests.coordinate_fourier, Complex.ofReal_re]
    exact (WP.V5.Spectral.ActualMovingTests.coordinate_mapsTo (traceMovingMultiplier b)
      (show 1/4-ell ∈ Icc 0 (1/4) from ⟨sub_nonneg.mpr hquarter.le, by linarith⟩)).1
  have hPC (w : Lp ℂ 2 Area) :
      ((J ((U).symm (P w)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => if Energy t = ell then J ((U).symm w) t else 0 := by
    change (J ((U).symm ((U) (K.starProjection ((U).symm w)))) : Index → ℂ) =ᵐ[SpectralMeasure] _
    rw [(U).symm_apply_apply]
    exact actual_energy_projection_native_coefficients A B W g n hs X modes hModes J hn hRcoeff ell hell ((U).symm w)
  obtain ⟨hI,hS⟩ := hasSum_native_spectral_fibre_cut_diagonal
    A B W g n hs X modes b hModes J hn L hL Q E u hE hIdent hU hu hBruin hRcoeff hNative
    ell hVal P hPC basis
  refine ⟨hI,?_⟩
  have hSym (x y : Lp ℂ 2 Area) : inner ℂ (χ x) y = inner ℂ x (χ y) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (actualTruncationCutoff_selfAdjoint A B W g n hs X (truncationHeight L Q) hY) x y
  have hStar := eb.starProjection_eq_sum_rankOne
  have hOp : χ.comp (P.comp χ) = ∑ j : κ, InnerProductSpace.rankOne ℂ (v j) (v j) := by
    ext x : 1
    change χ ((U) (K.starProjection ((U).symm (χ x)))) =
      (∑ j : κ, InnerProductSpace.rankOne ℂ (v j) (v j)) x
    rw [hStar]
    simp only [sum_apply, map_sum, InnerProductSpace.rankOne_apply, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : inner ℂ (eb j : NativeL2) ((U).symm (χ x)) =
        inner ℂ (χ ((U) (eb j : NativeL2))) x := by
      rw [← (U).inner_map_map, (U).apply_symm_apply, hSym]
    rw [he]
  let rows := fun j : κ => InnerProductSpace.rankOne ℂ (v j) (v j)
  have hRows : HasSum rows (χ.comp (P.comp χ)) := by
    rw [hOp]
    exact hasSum_fintype rows
  have hTrace := (rankOne_series_diagonal_trace v v (χ.comp (P.comp χ))
    (hasSum_fintype fun j => ‖rows j‖).summable hRows basis).2
  let C := sourceTraceColumn A B W g n hs X modes E hE (truncationHeight L Q) hY
  change (∫ t, (if Energy t = ell then (1 : ℝ) else 0) * ‖C t‖^2 ∂SpectralMeasure) =
    ∑ j : κ, ‖v j‖^2
  apply Complex.ofReal_injective
  calc
    _ = ∑' j : κ, inner ℂ (v j) (v j) := hS.unique hTrace
    _ = ∑' j : κ, ((‖v j‖^2 : ℝ) : ℂ) := by
      apply tsum_congr
      intro j
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖v j‖ : ℝ) : ℂ)^2 = ((‖v j‖^2 : ℝ) : ℂ)
      exact (Complex.ofReal_pow _ _).symm
    _ = ∑ j : κ, ((‖v j‖^2 : ℝ) : ℂ) := (hasSum_fintype _).tsum_eq
    _ = _ := by
      rw [Complex.ofReal_sum]

/-- For tests vanishing on the real spectral image, the removed Borel
trace is exactly the retained positive subquarter discrete spectrum.
The actual normalization cancels the whole zero-energy contribution. -/
theorem actual_huang_borel_exceptional_diagonal
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t => (((1 + Energy t)⁻¹ : ℝ) : ℂ) * J x t)
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    (hSupp : ∀ x : Interval, x.val ≤ 1 → ξ x = 0)
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let ψ := fun x : Interval => x.val * ξ x
    let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ
      (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
      (bump_borel_product_bound b ξ D hD)
    let Col := sourceTraceColumn A B W g n hs X modes E hE Y hY
    let f := fun t => ψ (Coordinate t) * ‖Col t‖^2
    let c := sourceNormalizedConstant A g n X
    let Z : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area := 1 - InnerProductSpace.rankOne ℂ c c
    let exceptional := {t : Index | 0 < Energy t ∧ Energy t < 1/4}
    HasSum (fun i => inner ℂ (basis i) (χ (M (Z (χ (basis i))))))
      ((∑' j : δ, exceptional.indicator f (Sum.inl j) : ℝ) : ℂ) := by
  dsimp only
  let hY := truncationHeight_ge_one L Q hL
  let C := sourceTraceColumn A B W g n hs X modes E hE (truncationHeight L Q) hY
  let ψ := fun x : Interval => x.val * ξ x
  let f := fun t => ψ (Coordinate t) * ‖C t‖^2
  let exceptional := {t : Index | 0 < Energy t ∧ Energy t < 1/4}
  let fPos := exceptional.indicator f
  let w := fun t : Index => if Energy t = 0 then (1 : ℝ) else 0
  let a := ψ (borelTraceEndpoint b)
  let μ := SpectralMeasure
  obtain ⟨hFint, hTrace⟩ :=
    actual_huang_borel_removed_diagonal_of_native_bruin A B W g n hs X modes b hModes
      J ξ hξ D hD hn L hL Q E u hE hIdent hU hu hBruin hRcoeff hNative basis
  obtain ⟨hWint, hW⟩ :=
    actual_zeroEnergy_spectral_mass_on_cut A B W g n hs X modes b hModes J
      hn L hL Q E u hE hIdent hU hu hBruin hRcoeff hNative basis
  have hMeas := spectralEnergy_measurable A B W g n hs X modes
  have hExc : MeasurableSet exceptional :=
    (measurableSet_lt measurable_const hMeas).inter (measurableSet_lt hMeas measurable_const)
  have hPint : Integrable fPos μ := hFint.indicator hExc
  have hWint' : Integrable (fun t => a * (w t * ‖C t‖^2)) μ := hWint.const_mul _
  have hDecomp (t : Index) : f t = fPos t + a * (w t * ‖C t‖^2) := by
    by_cases h0 : Energy t = 0
    · have hNot : t ∉ exceptional := by change ¬ (0 < Energy t ∧ _); simp [h0]
      have hAt : Coordinate t = borelTraceEndpoint b := by
        apply Subtype.ext
        change laplaceValue (traceMovingMultiplier b) (Energy t) = huangMultiplierA b
        rw [h0, laplaceValue_zero, trace_moving_multiplier_endpoint]
      change ψ (Coordinate t) * ‖C t‖^2 = exceptional.indicator f t + a * (w t * ‖C t‖^2)
      rw [hAt, indicator_of_notMem hNot, show w t = 1 from ite_eq_left h0, one_mul, zero_add]
    · have he : 0 < Energy t :=
        lt_of_le_of_ne (spectralEnergy_nonneg A B W g n hs X modes hModes t) (Ne.symm h0)
      by_cases hq : Energy t < 1/4
      · have hMem : t ∈ exceptional := ⟨he,hq⟩
        change f t = exceptional.indicator f t + a * (w t * ‖C t‖^2)
        rw [indicator_of_mem hMem, show w t = 0 from ite_eq_right h0, zero_mul, mul_zero, add_zero]
      · have hNot : t ∉ exceptional := fun h => hq h.2
        have hRange : (Coordinate t).val ≤ 1 :=
          ((laplaceValue_range (traceMovingMultiplier b) (Energy t) he.le).2 (le_of_not_gt hq)).2
        change (Coordinate t).val * ξ (Coordinate t) * ‖C t‖^2 =
          exceptional.indicator f t + a * (w t * ‖C t‖^2)
        rw [hSupp _ hRange, indicator_of_notMem hNot, show w t = 0 from ite_eq_right h0]
        simp only [mul_zero, zero_mul, add_zero]
  have hInts : (∫ t, f t ∂μ) =
      (∫ t, fPos t ∂μ) + a * (1 - (n : ℝ) / (surfaceArea g n * truncationHeight L Q)) := calc
    _ = ∫ t, (fPos t + a * (w t * ‖C t‖^2)) ∂μ :=
      integral_congr_ae (ae_of_all _ hDecomp)
    _ = _ := by rw [integral_add hPint hWint', integral_const_mul, hW]
  have hCont (j : Fin n) (r : ℝ) : fPos (Sum.inr (j,r)) = 0 := by
    apply indicator_of_notMem
    intro ht
    have h := ht.2
    change (1/4 : ℝ) + r^2 < 1/4 at h
    linarith only [h, sq_nonneg r]
  have hPos : (∫ t, fPos t ∂μ) = ∑' j : δ, fPos (Sum.inl j) := by
    rw [integral_full_spectral_measure (n := n) fPos hPint]
    simp only [hCont, integral_zero, Finset.sum_const_zero, mul_zero, add_zero]
  have hNumeric :
      ((∑' j : δ, f (Sum.inl j)) +
        (1 / (4 * Real.pi)) * ∑ j : Fin n, ∫ r : ℝ, f (Sum.inr (j,r))) -
        a * (1 - (n : ℝ) / (surfaceArea g n * truncationHeight L Q)) =
      ∑' j : δ, fPos (Sum.inl j) := by
    rw [← integral_full_spectral_measure (n := n) f hFint, hInts, hPos, add_sub_cancel_right]
  dsimp only at hTrace
  exact (congrArg Complex.ofReal hNumeric) ▸ hTrace

end WP.V5.AmbientSpectral
