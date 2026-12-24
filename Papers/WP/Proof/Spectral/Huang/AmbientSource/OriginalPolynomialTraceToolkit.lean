import Papers.WP.Proof.Spectral.Huang.AmbientSource.NativeBruinCutCoefficients
import Papers.WP.Proof.Spectral.Huang.AmbientSource.OriginalPolynomialSpectralReadout
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.RemovedTraceDecomposition
import Papers.WP.Proof.Spectral.Huang.Detector.AreaBounds

/-! The original compressed polynomial trace on the common physical
surface, cutoff, spectral transform and geometric catalogue. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w d

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic WP.V5.Spectral.HuangContinuous
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.Geometry.HyperbolicModel
open Set Filter MeasureTheory Polynomial
open scoped UpperHalfPlane MatrixGroups ENNReal ComplexConjugate

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (hn : 1 ≤ n)

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Area" => QuotientSurface.area Surface
local notation "Space" => Lp ℂ 2 Area
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "Native" => ActualPDE.Surface Γ
local notation "NativeArea" => ActualPDE.surfaceArea Γ
local notation "NativeL2" => ActualPDE.L2Space Γ
local notation "U" => sourceNativeL2Equiv Surface (hc g n X) (sourceLift W g n hs X)
local notation "CuspSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X

variable {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (E : SourceEisensteinSections A B W g n hs X)
  (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
  (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))

local notation "Index" => δ ⊕ (Fin n × ℝ)
local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "Energy" => sourceTraceEnergy A B W g n hs X modes
local notation "R" => actualHuangNativeShiftedInverse A B W g n hs X hn
local notation "Mode" => nativeBruinCoefficientMode A B W g n hs X E u

/-- The original compressed trace lemma for the same complete surface.
The native Bruin expansion and its normalized coefficient law are the
ordinary fixed-surface spectral inputs. -/
theorem actual_original_compressed_polynomial_trace
    (b : HuangBump) (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ)*L) K)
    (Q : ℕ) (p : Polynomial ℝ) (hDeg : (Polynomial.X*p).natDegree ≤ Q)
    (hIdent : EisensteinIdentification Γ (CuspSource).atlas E)
    (hU : ∀ j, Measurable (u j)) (hu : ∀ j, u j =ᵐ[NativeArea] ((modes j).2.val : Native → ℂ))
    (hMode : ∀ j, (modes j).2.val ≠ 0)
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b p)
    (hBase : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (J : NativeL2 →ₗᵢ[ℂ] Lp ℂ 2 SpectralMeasure)
    (hRcoeff : ∀ v : NativeL2, ((J ((R) v) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
      fun t => (((1+Energy t)⁻¹:ℝ):ℂ)*J v t)
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Space, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y * conj (Mode t y) ∂NativeArea)
    {ι : Type*} (basis : HilbertBasis ι ℂ Space) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let M := actualHuangBumpOperator A B W g n hs X hn b
    let T := actualHuangPolynomial A B W g n hs X hn b p
    let τ := actualTrace A B W g n hs X b Q p L
    let τ₀ := actualRemovedTrace A B W g n hs X b Q p L
    let Z : Space →L[ℂ] Space := 1 - InnerProductSpace.rankOne ℂ
      (sourceNormalizedConstant A g n X) (sourceNormalizedConstant A g n X)
    let Rχ := (actualHuangBumpSqrt A B W g n hs X hn b).comp χ
    let rows := fun i => InnerProductSpace.rankOne ℂ
      (Rχ.adjoint ((aeval M p) (basis i))) (Rχ.adjoint (basis i))
    let f := fun t => sourceTracePolynomialWeight A B W g n hs X modes b p t *
      ‖sourceTraceColumn A B W g n hs X modes E hE Y hY t‖^2
    (Summable (fun i => ‖rows i‖) ∧ HasSum rows (χ.comp (T.comp χ))) ∧
    HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i))))) (τ : ℂ) ∧
    (τ = (surfaceArea g n-(n:ℝ)/Y)*realSpectralIdentityTerm b p +
      (n:ℝ)*parabolicTerm b p L Q +
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L)) ∧
    (Integrable f SpectralMeasure ∧ τ = (∑' j : δ, f (Sum.inl j)) +
      (1/(4*Real.pi))*∑ j : Fin n, ∫ r : ℝ, f (Sum.inr (j,r))) ∧
    HasSum (fun i => inner ℂ (basis i) (χ (T (Z (χ (basis i)))))) (τ₀ : ℂ) ∧
    (0 ≤ actualTrace A B W g n hs X b Q 1 L ∧
      |τ| ≤ huangPolynomialNorm b p * actualTrace A B W g n hs X b Q 1 L) ∧
    ((∀ x ∈ spectrum ℝ M, 0 ≤ (Polynomial.X*p).eval x) → 0 ≤ τ ∧ 0 ≤ τ₀) := by
  dsimp only
  let hY := truncationHeight_ge_one L Q hL
  have hC := nativeBruinResolventCoefficients_of_native_pairing A B W g n hs X modes E u hE
    (truncationHeight L Q) hY hn J hu hRcoeff hNative
  have hFull := actual_huang_full_diagonal_of_bruin_coefficients A B W g n hs X hn modes E hE b p
    L Q hY u hIdent hU hu hMode hBruin hBase J hC basis
  have hLinear := actual_huang_full_diagonal_of_bruin_coefficients A B W g n hs X hn modes E hE b 1
    L Q hY u hIdent hU hu hMode hBase hBase J hC basis
  have hRows := actual_huang_truncation_rankOne_series A B W g n hs X hn b L Q hY basis
    (aeval (actualHuangBumpOperator A B W g n hs X hn b) p) hLinear
  have hSand := actual_huang_polynomial_sandwich A B W g n hs X hn b p (truncationHeight L Q) hY
  dsimp only at hSand hRows
  rw [← hSand] at hRows
  refine ⟨hRows,hFull,?_,?_,?_,?_,?_⟩
  · exact actual_original_geometric_trace_fourier_identity A B W g n hs X b L K hL hK hTests Q p hDeg
  · exact actual_original_polynomial_spectral_readout A B W g n hs X modes E u b L Q p hE hY
      hIdent hU hu hMode hBruin hBase
  · exact actual_huang_removed_polynomial_diagonal A B W g n hs X hn b L Q p hL hY basis hFull
  · apply actual_huang_polynomial_trace_domination_of_full A B W g n hs X hn b L Q p hY basis
    intro q hq
    rcases Set.mem_insert_iff.mp hq with h | h
    · rw [h]
      exact hLinear
    · rw [Set.mem_singleton_iff.mp h]
      exact hFull
  · intro hPos
    exact actual_huang_polynomial_traces_nonneg A B W g n hs X hn b L Q p hL hY basis hPos hFull

end WP.V5.AmbientSpectral
