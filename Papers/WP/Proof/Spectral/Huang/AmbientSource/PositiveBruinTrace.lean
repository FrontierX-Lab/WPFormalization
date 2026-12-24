import Papers.WP.Proof.Spectral.Huang.AmbientSource.PositiveBruinJointIntegrability
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness

/-! The original polynomial trace follows from the ordinary local
spectral expansion on the literal coherent quotient and its quadratic
spectral transform identity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w d i
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.HuangContinuous WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.SourceProposal
open Set MeasureTheory Polynomial

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Area" => QuotientSurface.area Surface
local notation "Lift" => sourceLift W g n hs X
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "Native" => ActualPDE.Surface Γ
local notation "NativeArea" => ActualPDE.surfaceArea Γ
local notation "Coord" => sourceIsometry Surface (hc g n X) Lift
local notation "CuspSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X

/-- Every nonzero literal closed-Laplace mode has nonnegative energy. -/
theorem sourceTraceEigenmode_energy_nonneg (mode : SourceTraceEigenmode A B W g n hs X)
    (hMode : mode.2.val ≠ 0) : 0 ≤ mode.1 := by
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  let v := mode.2.val
  obtain ⟨hv,hEig⟩ := (WP.V5.Spectral.FunnelSmallSpectrumProof.mem_eigenspace_iff
    (ActualOperator.laplacian Γ hG) mode.1 v).mp mode.2.property
  have h := ActualOperator.laplacian_nonnegative Γ hG ⟨v,hv⟩
  rw [hEig,inner_smul_right,inner_self_eq_norm_sq_to_K] at h
  change 0 ≤ ((mode.1 : ℂ) * ((‖v‖ : ℝ) : ℂ)^2).re at h
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] at h
  have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hMode
  exact nonneg_of_mul_nonneg_left h (pow_pos hvPos 2)

variable {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (E : SourceEisensteinSections A B W g n hs X)
  (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
  (hn : 1 ≤ n) (b : HuangBump) (L : ℝ) (Q : ℕ) (p : Polynomial ℝ)
  (hY : 1 ≤ truncationHeight L Q)

local notation "Y" => truncationHeight L Q
local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "Weight" => sourceTracePolynomialWeight A B W g n hs X modes b p
local notation "χ" => actualTruncationCutoff A B W g n hs X Y hY
local notation "T" => actualHuangPolynomial A B W g n hs X hn b p

/-- The whole polynomial diagonal on the original surface. The explicit
spectral inputs are the native pretrace and quadratic spectral identities.
The absolute base expansion supplies the whole compact-local signed integral. -/
theorem actual_huang_full_diagonal_of_positive_bruin
    (hIdent : EisensteinIdentification Γ (CuspSource).atlas E)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[NativeArea] ((modes j).2.val : Native → ℂ))
    (hMode : ∀ j, (modes j).2.val ≠ 0)
    (hBruin : NativeBruinDiagonal A B W g n hs X modes E b p u)
    (hBruinBase : NativeBruinDiagonal A B W g n hs X modes E b 1 u)
    (hAbs : ∀ x : Native, Integrable (fun t => sourceTracePolynomialWeight A B W g n hs X modes b 1 t *
      nativeBruinTraceDensity A B W g n hs X E u t x) SpectralMeasure)
    (hParseval : ∀ v : Lp ℂ 2 Area,
      inner ℂ v (χ (T (χ v))) =
        ((∫ t, Weight t * ‖inner ℂ (sourceTraceColumn A B W g n hs X modes E hE Y hY t) v‖^2
          ∂SpectralMeasure : ℝ):ℂ))
    {ι : Type i} (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    HasSum (fun j => inner ℂ (basis j) (χ (T (χ (basis j)))))
      ((actualTrace A B W g n hs X b Q p L : ℝ):ℂ) := by
  refine actual_huang_full_diagonal_of_pretrace A B W g n hs X modes E hE hn b L Q p hY basis ?_ ?_ hParseval ?_
  · exact sourceTraceColumn_aestronglyMeasurable A B W g n hs X E hIdent hE modes Y hY
  · exact sourceTraceJointIntegrable_of_positive_bruin A B W g n hs X modes E u b p Y hIdent hE hU hu
      (fun j => sourceTraceEigenmode_energy_nonneg A B W g n hs X (modes j) (hMode j)) hY hBruinBase hAbs
  · exact actual_truncation_diagonal_of_native_bruin A B W g n hs X modes E b p u hu hBruin Y

end WP.V5.AmbientSpectral
