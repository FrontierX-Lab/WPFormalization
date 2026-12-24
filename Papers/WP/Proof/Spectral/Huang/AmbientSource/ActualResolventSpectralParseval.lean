import Papers.WP.Proof.Spectral.Huang.AmbientSource.ResolventSpectralParseval
import Papers.WP.Proof.Spectral.Huang.AmbientSource.BruinHeightPretrace

/-! The ordinary spectral coefficient isometry and its action under the
actual shifted inverse imply the exact physical quadratic spectral identity. -/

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
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.SourceProposal WP.Geometry.HyperbolicModel
open Set Filter MeasureTheory Polynomial
open scoped UpperHalfPlane MatrixGroups CStarAlgebra

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (hn : 1 ≤ n)

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Area" => QuotientSurface.area Surface
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "NativeL2" => ActualPDE.L2Space Γ
local notation "NativeArea" => ActualPDE.surfaceArea Γ
local notation "Native" => ActualPDE.Surface Γ
local notation "CuspSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X
local notation "U" => sourceNativeL2Equiv Surface (hc g n X) (sourceLift W g n hs X)
local notation "R" => actualHuangNativeShiftedInverse A B W g n hs X hn

private theorem actual_huang_polynomial_native_cfc (b : HuangBump) (p : Polynomial ℝ)
    (v : Lp ℂ 2 Area) :
    actualHuangPolynomial A B W g n hs X hn b p v =
      (U) (cfc (p := IsSelfAdjoint) (fun x => (Polynomial.X*p).eval
        (resolventValue (traceMovingMultiplier b) x)) (R) ((U).symm v)) := by
  let F := resolventValue (traceMovingMultiplier b)
  let Q := Polynomial.X*p
  let M := cfc (p := IsSelfAdjoint) F (R)
  let φ : (NativeL2 →L[ℂ] NativeL2) →ₐ[ℝ] (Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area) :=
    ((U).conjStarAlgEquiv.toAlgEquiv.restrictScalars ℝ).toAlgHom
  obtain ⟨hR,_⟩ := actualHuangNativeShiftedInverse_data A B W g n hs X hn
  have hCFC : cfc (p := IsSelfAdjoint) (fun x => Q.eval (F x)) (R) = aeval M Q :=
    cfc_map_polynomial Q F (R) hR (resolventValue_continuous _).continuousOn
  change actualHuangPolynomial A B W g n hs X hn b p v = _
  unfold actualHuangPolynomial actualHuangBumpOperator
  rw [actualHuangContinuousOperator_native_cfc, hCFC]
  change aeval (φ M) Q v = (U) (aeval M Q ((U).symm v))
  rw [aeval_algHom_apply φ]
  rfl

variable {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (E : SourceEisensteinSections A B W g n hs X)
  (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
  (Y : ℝ) (hY : 1 ≤ Y) (b : HuangBump) (p : Polynomial ℝ)

local notation "Index" => δ ⊕ (Fin n × ℝ)
local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "Energy" => sourceTraceEnergy A B W g n hs X modes
local notation "Weight" => sourceTracePolynomialWeight A B W g n hs X modes b p
local notation "Columns" => sourceTraceColumn A B W g n hs X modes E hE Y hY
local notation "χ" => actualTruncationCutoff A B W g n hs X Y hY
local notation "T" => actualHuangPolynomial A B W g n hs X hn b p

/-- Compatibility of the ordinary isometric spectral coefficients with
the literal native resolvent and with the actual compact cut. -/
def NativeBruinResolventCoefficients (J : NativeL2 →ₗᵢ[ℂ] Lp ℂ 2 SpectralMeasure) : Prop :=
  (∀ x : NativeL2, ((J ((R) x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
    fun t => (((1+Energy t)⁻¹:ℝ):ℂ)*J x t) ∧
  ∀ v : Lp ℂ 2 Area,
    ((J ((U).symm ((χ) v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
      fun t => inner ℂ (Columns t) v

/-- The ordinary same-surface isometric spectral coefficients and their
intertwining of the literal resolvent give `hParseval` for every polynomial
and every vector on the original physical truncation. -/
theorem actual_huang_parseval_of_bruin_resolvent
    (J : NativeL2 →ₗᵢ[ℂ] Lp ℂ 2 SpectralMeasure)
    (hCoefficients : NativeBruinResolventCoefficients A B W g n hs X hn modes E hE Y hY J)
    (hModes : ∀ j, (modes j).2.val ≠ 0) (v : Lp ℂ 2 Area) :
    inner ℂ v ((χ) ((T) ((χ) v))) =
      ((∫ t, Weight t * ‖inner ℂ (Columns t) v‖^2 ∂SpectralMeasure : ℝ):ℂ) := by
  rcases hCoefficients with ⟨hRcoeff,hCutCoeff⟩
  let v₀ := (U).symm ((χ) v)
  let f := fun x : ℝ => (Polynomial.X*p).eval (resolventValue (traceMovingMultiplier b) x)
  let r := fun t : Index => (1+Energy t)⁻¹
  have hEnergy (t : Index) : 0 ≤ Energy t := by
    cases t with
    | inl j => exact sourceTraceEigenmode_energy_nonneg A B W g n hs X (modes j) (hModes j)
    | inr q => change 0 ≤ 1/4+q.2^2; positivity
  have hr (t : Index) : r t ∈ Icc (0:ℝ) 1 := by
    have hOne : 1 ≤ 1+Energy t := le_add_of_nonneg_right (hEnergy t)
    exact ⟨inv_nonneg.mpr (zero_le_one.trans hOne),inv_le_one_of_one_le₀ hOne⟩
  let s := fun t : Index => (⟨r t,hr t⟩ : Icc (0:ℝ) 1)
  have hMeas : Measurable s := by
    have he : Measurable Energy := by
      unfold sourceTraceEnergy
      exact Measurable.sumElim (measurable_of_countable _) (by fun_prop)
    exact (measurable_const.add he).inv.subtype_mk
  have hf : Continuous f := (Polynomial.X*p).continuous.comp (resolventValue_continuous _)
  obtain ⟨hR,hrange⟩ := actualHuangNativeShiftedInverse_data A B W g n hs X hn
  have hQ := quadratic_cfc_of_resolvent_spectral_coefficients SpectralMeasure (R) hR hrange J s hMeas hRcoeff f hf v₀
  have hχ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (actualTruncationCutoff_selfAdjoint A B W g n hs X Y hY)
  calc
    _ = inner ℂ ((χ) v) ((T) ((χ) v)) := (hχ v ((T) ((χ) v))).symm
    _ = inner ℂ v₀ (cfc (p := IsSelfAdjoint) f (R) v₀) := by
      rw [actual_huang_polynomial_native_cfc]
      change inner ℂ ((χ) v) ((U) (cfc (p := IsSelfAdjoint) f (R) v₀)) = _
      have he : (U) v₀ = (χ) v := (U).apply_symm_apply _
      rw [← he]
      exact (U).inner_map_map v₀ (cfc (p := IsSelfAdjoint) f (R) v₀)
    _ = ((∫ t, f (s t).val * ‖J v₀ t‖^2 ∂SpectralMeasure : ℝ):ℂ) := hQ
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hCutCoeff v] with t ht
      rw [show J v₀ t = _ from ht]
      have hPos : 0 < 1+Energy t := by linarith only [hEnergy t]
      have hScalar : resolventValue (traceMovingMultiplier b) (s t).val =
          laplaceValue (traceMovingMultiplier b) (Energy t) := by
        dsimp only [s,r]
        rw [resolventValue,ite_eq_left (inv_pos.mpr hPos),inv_inv,add_sub_cancel_left]
      change (Polynomial.X*p).eval (resolventValue (traceMovingMultiplier b) (s t).val) * _ = _
      rw [hScalar]
      rfl

/-- Full fixed-surface polynomial diagonal from the ordinary native
kernel expansion and the normalized spectral realization. -/
theorem actual_huang_full_diagonal_of_bruin_coefficients
    (L : ℝ) (Q : ℕ) (hYQ : 1 ≤ truncationHeight L Q)
    (u : δ → Native → ℂ)
    (hIdent : EisensteinIdentification Γ (CuspSource).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[NativeArea] ((modes j).2.val : Native → ℂ))
    (hMode : ∀ j, (modes j).2.val ≠ 0)
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b p)
    (hBase : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (J : NativeL2 →ₗᵢ[ℂ] Lp ℂ 2 SpectralMeasure)
    (hCoefficients : NativeBruinResolventCoefficients A B W g n hs X hn modes E hE
      (truncationHeight L Q) hYQ J)
    {ι : Type*} (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hYQ
    HasSum (fun j => inner ℂ (basis j) (cut ((T) (cut (basis j)))))
      ((actualTrace A B W g n hs X b Q p L : ℝ):ℂ) := by
  dsimp only
  obtain ⟨hDiag,_⟩ := native_bruin_diagonal_of_height_expansion A B W g n hs X modes E u b p hBruin
  obtain ⟨hDiagBase,hAbs⟩ := native_bruin_diagonal_of_height_expansion A B W g n hs X modes E u b 1 hBase
  exact actual_huang_full_diagonal_of_positive_bruin A B W g n hs X modes E u hn b L Q p hYQ
    hIdent hE hU hu hMode hDiag hDiagBase hAbs
    (actual_huang_parseval_of_bruin_resolvent A B W g n hs X hn modes E hE
      (truncationHeight L Q) hYQ b p J hCoefficients hMode) basis

end WP.V5.AmbientSpectral
