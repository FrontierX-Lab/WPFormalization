import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualResolventSpectralParseval
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorCountFromTrace

/-! The original detector bound (J.27), using the native Bruin coefficients
at the same cutoff as the counted subquarter spectrum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w d

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open Set Filter MeasureTheory Polynomial
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.AmbientSpectral

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (hn : 1 ≤ n)

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Space" => Lp ℂ 2 (QuotientSurface.area Surface)
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "Native" => ActualPDE.Surface Γ
local notation "NativeArea" => ActualPDE.surfaceArea Γ
local notation "CuspsOfSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X

variable (δ : Type d) [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]
  (b : HuangBump) (L : ℝ) (Q : ℕ) (hY : 1 ≤ truncationHeight L Q) (p : Polynomial ℝ)

/-- Classical fixed-surface data for the two native Bruin expansions
and their normalized resolvent coefficients. Each field specifies the
existing ordinary spectral input on the same quotient and cusp atlas. -/
structure NativeBruinPolynomialTraceData where
  modes : δ → SourceTraceEigenmode A B W g n hs X
  eisenstein : SourceEisensteinSections A B W g n hs X
  representative : δ → Native → ℂ
  eisenstein_continuous : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X eisenstein j r)
  eisenstein_identification : EisensteinIdentification Γ (CuspsOfSource).atlas eisenstein
  representative_measurable : ∀ j, Measurable (representative j)
  representative_eq : ∀ j, representative j =ᵐ[NativeArea] ((modes j).2.val : Native → ℂ)
  mode_ne_zero : ∀ j, (modes j).2.val ≠ 0
  polynomial_expansion : NativeBruinHeightExpansion A B W g n hs X modes eisenstein representative b p
  base_expansion : NativeBruinHeightExpansion A B W g n hs X modes eisenstein representative b 1
  transform : ActualPDE.L2Space Γ →ₗᵢ[ℂ] Lp ℂ 2 (normalizedFullSpectralMeasure (δ := δ) n)
  coefficients : NativeBruinResolventCoefficients A B W g n hs X hn modes eisenstein
    eisenstein_continuous (truncationHeight L Q) hY transform

theorem NativeBruinPolynomialTraceData.full_diagonal
    (D : NativeBruinPolynomialTraceData A B W g n hs X hn δ b L Q hY p)
    {ι : Type*} (basis : HilbertBasis ι ℂ Space) :
    let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
    let T := actualHuangPolynomial A B W g n hs X hn b p
    HasSum (fun i => inner ℂ (basis i) (χ (T (χ (basis i)))))
      ((actualTrace A B W g n hs X b Q p L : ℝ) : ℂ) :=
  actual_huang_full_diagonal_of_bruin_coefficients A B W g n hs X hn
    D.modes D.eisenstein D.eisenstein_continuous b p L Q hY D.representative
    D.eisenstein_identification D.representative_measurable D.representative_eq
    D.mode_ne_zero D.polynomial_expansion D.base_expansion D.transform D.coefficients basis

end WP.V5.AmbientSpectral

namespace WP.V5.Spectral.ActualTraceReview
open WP.V5.AmbientSpectral

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
  (g n Q : ℕ) (hs : WP.Stable g n) (hn : 1 ≤ n) (X : G.Moduli g n (fun _ => 0))
  {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]

include R in
/-- The cusped case of (J.27) for the original binomial quotient. The
fixed-surface Bruin data supply the full physical diagonal, and the
Hilbert basis is chosen on the same physical L² space. -/
theorem actual_j27_count_of_native_bruin_coefficients
    (b : HuangBump) (L ε : ℝ) (hL : 1 ≤ L) (hε : 0 < ε) (hεq : ε < 1/4)
    (hDegree : detectorDegreeThreshold b L ε ≤ Q)
    (D : NativeBruinPolynomialTraceData A.ambient B W g n hs X hn δ b L Q
      (truncationHeight_ge_one L Q (zero_le_one.trans hL))
      (detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q)) :
    (huangPositiveCount S X (1/4-ε) : ℝ) ≤
      4*DetectorProof.actualRemovedTrace A B W g n hs X b Q
        (detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q) L := by
  obtain ⟨_,basis,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (A.ambient.model g n X).surface.area)
  have hFull := NativeBruinPolynomialTraceData.full_diagonal A.ambient B W g n hs X hn δ b L Q
    (truncationHeight_ge_one L Q (zero_le_one.trans hL))
    (detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q) D basis
  exact actual_j27_count_from_full_diagonal A B W S R g n Q hs hn X b L ε hL hε hεq
    hDegree basis hFull

/-- The existing ordinary Bruin data on each source surface used by the
literal detector. Its spectral index may vary with the surface. -/
abbrev NativeBruinDetectorSource (b : HuangBump) (L ε : ℝ) (hL : 1 ≤ L) : Prop :=
  ∀ (g n Q : ℕ) (hs : WP.Stable g n) (hn : 1 ≤ n),
    detectorDegreeThreshold b L ε ≤ Q → ∀ X : G.Moduli g n (fun _ => 0),
    ∃ (δ : Type d) (m : MeasurableSpace δ), letI := m
      ∃ hM : MeasurableSingletonClass δ, letI := hM
        ∃ hC : Countable δ, letI := hC
          Nonempty (NativeBruinPolynomialTraceData A.ambient B W g n hs X hn δ b L Q
            (truncationHeight_ge_one L Q (zero_le_one.trans hL))
            (detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q))

include R hn in
theorem actual_cusped_detector_count_of_native_bruin
    (b : HuangBump) (L ε : ℝ) (hL : 1 ≤ L) (hε : 0 < ε) (hεq : ε < 1/4)
    (hNative : NativeBruinDetectorSource.{u,v,w,d} A B W b L ε hL)
    (hDegree : detectorDegreeThreshold b L ε ≤ Q) :
    (huangPositiveCount S X (1/4-ε) : ℝ) ≤
      4*DetectorProof.actualRemovedTrace A B W g n hs X b Q
        (detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q) L := by
  obtain ⟨δ,m,hM,hC,⟨F⟩⟩ := hNative g n Q hs hn hDegree X
  exact @actual_j27_count_of_native_bruin_coefficients P G H A B W S R g n Q hs hn X
    δ m hM hC b L ε hL hε hεq hDegree F

end WP.V5.Spectral.ActualTraceReview
