import Papers.WP.Proof.Spectral.Huang.AmbientSource.BruinHeightTransform
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PositiveBruinTrace

/-! The ordinary Bruin kernel expansion read in its geometric spherical
normalization gives the actual Huang diagonal on the original cut. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w d

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.HuangContinuous
open WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.MultiplierProperties
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel
open Set MeasureTheory Polynomial
open scoped UpperHalfPlane MatrixGroups

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Area" => QuotientSurface.area Surface
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "Native" => ActualPDE.Surface Γ
local notation "NativeArea" => ActualPDE.surfaceArea Γ
local notation "CuspSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X

variable {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (E : SourceEisensteinSections A B W g n hs X)
  (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
  (b : HuangBump) (p : Polynomial ℝ)

local notation "Index" => δ ⊕ (Fin n × ℝ)
local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "Weight" => sourceTracePolynomialWeight A B W g n hs X modes b p
local notation "NativeDensity" => nativeBruinTraceDensity A B W g n hs X E u

/-- The discrete parameter solves `s(1-s)=λ`. The continuous row keeps
exactly the full real line and the original oriented cusp coordinate. -/
def nativeBruinHeightWeight : Index → ℝ := Sum.elim
  (fun j => (huangBruinHeightTransform b p ((1/2:ℂ)+Complex.I*laplaceParameter (modes j).1)).re)
  (fun t => (huangBruinHeightTransform b p ((1/2:ℂ)+(t.2:ℂ)*Complex.I)).re)

omit [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ] in
/-- The original geometric weights on both spectral branches are the same
closed-Laplace polynomial weights used in the physical Hilbert trace. -/
theorem nativeBruinHeightWeight_eq : nativeBruinHeightWeight A B W g n hs X modes b p = Weight := by
  funext t
  cases t with
  | inl j =>
    change (huangBruinHeightTransform b p ((1/2:ℂ)+Complex.I*laplaceParameter (modes j).1)).re = _
    rw [huangBruinHeightTransform_energy,Complex.ofReal_re]
    rfl
  | inr q =>
    change (huangBruinHeightTransform b p ((1/2:ℂ)+(q.2:ℂ)*Complex.I)).re = _
    rw [huangBruinHeightTransform_real,Complex.ofReal_re,sourceTracePolynomialWeight_inr]

local notation "HeightWeight" => nativeBruinHeightWeight A B W g n hs X modes b p

/-- This is the diagonal of Bruin (3.11) on the same quotient, written
with the multiplier from (3.2) evaluated at the unit height wave. -/
def NativeBruinHeightExpansion : Prop :=
  (∀ x : Native, Integrable (fun t => HeightWeight t * NativeDensity t x) SpectralMeasure) ∧
  ∀ z : ℍ,
    periodizedAbelKernel Γ (huangPolynomialTest b (Polynomial.X*p)) z z =
      (∑' j : δ, HeightWeight (Sum.inl j) * Complex.normSq (u j (OrbitSurface.projection Γ z))) +
      (1/(4*Real.pi))*∑ j : Fin n, ∫ r : ℝ,
        HeightWeight (Sum.inr (j,r)) *
        Complex.normSq (E ((CuspSource).labels j) ((1/2:ℂ)+(r:ℂ)*Complex.I)
          (OrbitSurface.projection Γ z))

/-- Bruin's original native expansion yields the Huang diagonal and
absolute local integrability in the existing exact normalization. -/
theorem native_bruin_diagonal_of_height_expansion
    (h : NativeBruinHeightExpansion A B W g n hs X modes E u b p) :
    NativeBruinDiagonal A B W g n hs X modes E b p u ∧
      ∀ x : Native, Integrable (fun t => Weight t * NativeDensity t x) SpectralMeasure := by
  have he := nativeBruinHeightWeight_eq A B W g n hs X modes b p
  rcases h with ⟨hAbs,hOriginal⟩
  rw [he] at hAbs hOriginal
  refine ⟨?_,hAbs⟩
  apply native_bruin_diagonal_of_original_sum A B W g n hs X modes E b p u
  · intro z
    exact hAbs (OrbitSurface.projection Γ z)
  · intro z
    simpa only [sourceTracePolynomialWeight_inr] using hOriginal z

/-- There is no separate physical diagonal premise after the ordinary
Bruin expansion is supplied in its geometric normalization. -/
theorem actual_huang_hPretrace_of_bruin_height_expansion (Y : ℝ)
    (hu : ∀ j, u j =ᵐ[NativeArea] ((modes j).2.val : Native → ℂ))
    (h : NativeBruinHeightExpansion A B W g n hs X modes E u b p) :
    ∀ᵐ x ∂Area,
      (truncation A B W g n hs X Y).indicator
        (diagonalKernel Surface (huangPolynomialTest b (Polynomial.X*p))) x =
      ∫ t, Weight t * sourceTraceDensity A B W g n hs X modes E Y t x ∂SpectralMeasure :=
  actual_truncation_diagonal_of_native_bruin A B W g n hs X modes E b p u hu
    (native_bruin_diagonal_of_height_expansion A B W g n hs X modes E u b p h).1 Y

end WP.V5.AmbientSpectral
