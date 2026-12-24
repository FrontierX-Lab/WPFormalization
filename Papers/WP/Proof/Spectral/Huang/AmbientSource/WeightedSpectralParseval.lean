import Papers.WP.Proof.Spectral.Huang.AmbientSource.FiniteSpectrumDiagonal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! The Parseval interchange in the positive spectral expansion
of the common-cutoff trace, including signed polynomial tests. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open MeasureTheory

/-- Integrating a square-integrable weighted family of spectral columns
commutes with the sum of the squared coefficients against the spatial
Hilbert basis. The weight may have either sign. -/
theorem hasSum_weighted_spatial_parseval {E Ω ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace Ω] [Countable ι]
    (basis : HilbertBasis ι ℂ E) (μ : Measure Ω)
    (column : Ω → E) (weight : Ω → ℝ)
    (hColumn : AEStronglyMeasurable column μ) (hWeight : AEStronglyMeasurable weight μ)
    (hMass : Integrable (fun t => |weight t| * ‖column t‖^2) μ) :
    HasSum (fun i => ∫ t, weight t*‖inner ℂ (column t) (basis i)‖^2 ∂μ)
      (∫ t, weight t*‖column t‖^2 ∂μ) := by
  let F := fun i t => weight t*‖inner ℂ (column t) (basis i)‖^2
  let bound := fun i t => |weight t| * ‖inner ℂ (column t) (basis i)‖^2
  have hCoeff (i : ι) : Continuous (fun v : E => ‖inner ℂ v (basis i)‖^2) := by
    fun_prop
  have hMeas (i : ι) : AEStronglyMeasurable (F i) μ :=
    hWeight.mul ((hCoeff i).comp_aestronglyMeasurable hColumn)
  have hAbsSum (t : Ω) : HasSum (fun i => bound i t) (|weight t| * ‖column t‖^2) :=
    (basis_norm_coefficient_sum basis (column t)).mul_left (|weight t|)
  apply hasSum_integral_of_dominated_convergence bound hMeas
  · intro i
    exact ae_of_all _ fun t => by
      change ‖weight t*‖inner ℂ (column t) (basis i)‖^2‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖inner ℂ (column t) (basis i)‖)]
  · exact ae_of_all _ fun t => (hAbsSum t).summable
  · apply hMass.congr
    exact ae_of_all _ fun t => (hAbsSum t).tsum_eq.symm
  · exact ae_of_all _ fun t => (basis_norm_coefficient_sum basis (column t)).mul_left (weight t)

/-- The absolute weighted spectral mass and its diagonal integral come
from the same Fubini identity on the original area times spectral measure. -/
theorem integral_spectral_column_mass_eq_diagonal
    {E Ω X : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure Ω) (μ : Measure X) [SFinite ν] [SFinite μ]
    (column : Ω → E) (weight : Ω → ℝ) (density : Ω → X → ℝ)
    (hDensity : ∀ t x, 0 ≤ density t x)
    (hColumnNorm : ∀ t, ‖column t‖^2 = ∫ x, density t x ∂μ)
    (hJoint : Integrable (fun u : Ω × X => weight u.1*density u.1 u.2) (ν.prod μ))
    (diagonal : X → ℝ)
    (hDiagonal : ∀ᵐ x ∂μ, diagonal x = ∫ t, weight t*density t x ∂ν) :
    Integrable (fun t => |weight t| * ‖column t‖^2) ν ∧
      (∫ t, weight t*‖column t‖^2 ∂ν) = ∫ x, diagonal x ∂μ := by
  have hMass : Integrable (fun t => |weight t| * ‖column t‖^2) ν := by
    refine hJoint.norm.integral_prod_left.congr (ae_of_all _ ?_)
    intro t
    change (∫ x, ‖weight t*density t x‖ ∂μ) = |weight t| * ‖column t‖^2
    rw [hColumnNorm,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ‖weight t*density t x‖ = |weight t| * density t x
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hDensity t x)]
  have hTrace : (∫ t, weight t*‖column t‖^2 ∂ν) = ∫ x, diagonal x ∂μ := by
    calc
      _ = ∫ t, ∫ x, weight t*density t x ∂μ ∂ν := by
        apply integral_congr_ae
        exact ae_of_all _ fun t => by
          change weight t*‖column t‖^2 = ∫ x, weight t*density t x ∂μ
          rw [hColumnNorm,integral_const_mul]
      _ = ∫ u : Ω × X, weight u.1*density u.1 u.2 ∂ν.prod μ := (integral_prod _ hJoint).symm
      _ = ∫ x, ∫ t, weight t*density t x ∂ν ∂μ := integral_prod_symm _ hJoint
      _ = _ := integral_congr_ae (hDiagonal.mono (fun _ hx => hx.symm))
  exact ⟨hMass,hTrace⟩

/-- The quadratic spectral transform identity and the local pretrace
identity imply the full Hilbert diagonal. The same local squared-density
functions occur on both sides of the Fubini interchange. -/
theorem hasSum_diagonal_of_local_spectral_expansion
    {E Ω X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace Ω] [MeasurableSpace X] [Countable ι]
    (basis : HilbertBasis ι ℂ E) (ν : Measure Ω) (μ : Measure X) [SFinite ν] [SFinite μ]
    (column : Ω → E) (weight : Ω → ℝ) (density : Ω → X → ℝ)
    (hColumn : AEStronglyMeasurable column ν) (hWeight : AEStronglyMeasurable weight ν)
    (hDensity : ∀ t x, 0 ≤ density t x)
    (hColumnNorm : ∀ t, ‖column t‖^2 = ∫ x, density t x ∂μ)
    (hJoint : Integrable (fun u : Ω × X => weight u.1*density u.1 u.2) (ν.prod μ))
    (quad : ι → ℂ) (diagonal : X → ℝ)
    (hQuad : ∀ i, quad i =
      ((∫ t, weight t*‖inner ℂ (column t) (basis i)‖^2 ∂ν : ℝ):ℂ))
    (hDiagonal : ∀ᵐ x ∂μ, diagonal x = ∫ t, weight t*density t x ∂ν) :
    HasSum quad ((∫ x, diagonal x ∂μ : ℝ):ℂ) := by
  obtain ⟨hMass,hTrace⟩ := integral_spectral_column_mass_eq_diagonal
    ν μ column weight density hDensity hColumnNorm hJoint diagonal hDiagonal
  have hSum := hasSum_weighted_spatial_parseval basis ν column weight hColumn hWeight hMass
  rw [hTrace] at hSum
  rw [show quad = _ from funext hQuad]
  simpa only [Complex.ofRealCLM_apply,Function.comp_apply] using hSum.mapL Complex.ofRealCLM


end WP.V5.AmbientSpectral
