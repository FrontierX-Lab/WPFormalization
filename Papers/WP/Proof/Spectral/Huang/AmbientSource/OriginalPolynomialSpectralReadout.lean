import Papers.WP.Proof.Spectral.Huang.AmbientSource.BruinHeightPretrace
import Papers.WP.Proof.Spectral.Huang.AmbientSource.WeightedSpectralParseval

/-! The exact spectral trace in the original normalized discrete and
continuous coefficients, including absolute convergence of the two terms. -/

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
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.SourceProposal
open Set MeasureTheory Polynomial
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Area" => QuotientSurface.area Surface
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "NativeArea" => ActualPDE.surfaceArea Γ
local notation "CuspSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X

variable {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (E : SourceEisensteinSections A B W g n hs X)
  (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
  (b : HuangBump) (L : ℝ) (Q : ℕ) (p : Polynomial ℝ)
  (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
  (hY : 1 ≤ truncationHeight L Q)

local notation "Y" => truncationHeight L Q
local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "Weight" => sourceTracePolynomialWeight A B W g n hs X modes b p
local notation "Column" => sourceTraceColumn A B W g n hs X modes E hE Y hY
local notation "Density" => sourceTraceDensity A B W g n hs X modes E Y

/-- The geometric trace also equals the original discrete count plus
the full signed-width-one Eisenstein integral. The product integrability
is derived from the positive native Bruin test on the same physical cut. -/
theorem actual_original_polynomial_spectral_readout
    (hIdent : EisensteinIdentification Γ (CuspSource).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[NativeArea] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hMode : ∀ j, (modes j).2.val ≠ 0)
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b p)
    (hBase : NativeBruinHeightExpansion A B W g n hs X modes E u b 1) :
    let f := fun t => Weight t * ‖Column t‖^2
    Integrable f SpectralMeasure ∧
      actualTrace A B W g n hs X b Q p L =
        (∑' j : δ, f (Sum.inl j)) +
        (1/(4*Real.pi))*∑ j : Fin n, ∫ r : ℝ, f (Sum.inr (j,r)) := by
  dsimp only
  let ν := SpectralMeasure
  let μ := Area
  let f := fun t => Weight t * ‖Column t‖^2
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (QuotientSurface.finite_area Surface)⟩
  let : SFinite ν := by
    unfold ν normalizedFullSpectralMeasure normalizedEisensteinMeasure
    infer_instance
  obtain ⟨hDiagBase,hAbs⟩ :=
    native_bruin_diagonal_of_height_expansion A B W g n hs X modes E u b 1 hBase
  have hJoint := sourceTraceJointIntegrable_of_positive_bruin A B W g n hs X modes E u b p Y
    hIdent hE hU hu (fun j => sourceTraceEigenmode_energy_nonneg A B W g n hs X (modes j) (hMode j))
    hY hDiagBase hAbs
  have hAt := actual_huang_hPretrace_of_bruin_height_expansion A B W g n hs X modes E u b p Y hu hBruin
  obtain ⟨hMass,hTrace⟩ := integral_spectral_column_mass_eq_diagonal ν μ
    Column Weight Density (sourceTraceDensity_nonneg A B W g n hs X modes E Y)
    (sourceTraceColumn_norm_sq A B W g n hs X modes E hE Y hY) hJoint _ hAt
  have hColumn := sourceTraceColumn_aestronglyMeasurable A B W g n hs X E hIdent hE modes Y hY
  have hEnergy : Measurable (sourceTraceEnergy A B W g n hs X modes) := by
    unfold sourceTraceEnergy
    exact Measurable.sumElim (measurable_of_countable _) (by fun_prop)
  have hWeight : AEStronglyMeasurable Weight ν :=
    (((Polynomial.X*p).continuous.comp (laplaceValue_continuous (traceMovingMultiplier b))).measurable.comp
      hEnergy).aestronglyMeasurable
  have hSigned : Integrable f ν := hMass.mono'
    (hWeight.mul (hColumn.norm.pow 2)) (ae_of_all _ fun t => by
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖Column t‖)])
  rw [integral_indicator (actual_truncation_area A B W g n hs X Y hY).1] at hTrace
  exact ⟨hSigned,hTrace.symm.trans (integral_full_spectral_measure (n := n) f hSigned)⟩

end WP.V5.AmbientSpectral
