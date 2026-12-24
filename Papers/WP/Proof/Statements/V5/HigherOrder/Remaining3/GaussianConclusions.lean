import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.GaussianDefinitions

/-! Full Gaussian conclusions on the actual finite model and actual CG2 recipe.
These propositions are produced together with the source-model certificate;
none is an interface input or an extra hypothesis of the public producer. -/
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology BigOperators ENNReal
namespace WP.V5.Task2.HigherOrder.Remaining3
open WP WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

/-- The actual R(k), its actual Stirling formal series and inverse, on a linear
order window. This is a desired quantitative conclusion, not ordinary data. -/
def PoissonRControl (CR DR cR : ℝ) : Prop :=
  0 < CR ∧ 0 < DR ∧ 0 < cR ∧ ∀ k K : ℕ, 1 ≤ k → (K : ℝ) ≤ cR*k →
    |Real.log (poissonR k)-∑ j ∈ Finset.range (K+1),
      PowerSeries.coeff j poissonStirlingLog/(k : ℝ)^j|+
    |poissonR k-∑ j ∈ Finset.range (K+1),
      PowerSeries.coeff j poissonStirlingSeries/(k : ℝ)^j|+
    |(poissonR k)⁻¹-∑ j ∈ Finset.range (K+1),
      PowerSeries.coeff j (poissonStirlingSeries⁻¹)/(k : ℝ)^j| ≤
        CR*DR^(K+1)*((K+1).factorial : ℝ)/(k : ℝ)^(K+1)

/-- Complete source Gaussian-coordinate and growing-order conclusions, on the
same Omega/L/S/Bc/Yc/kappa/tau as the joint finite model. -/
def GaussianConclusions (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (νstar Bfe κ τ a H : ℝ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar)
    (Ctilde Cn Bn cp CR DR cR : ℝ) : Prop :=
  0 < Ctilde ∧ 1 ≤ Cn ∧ 1 ≤ Bn ∧ 0 < cp ∧ τ < D.radius ∧
  PoissonRControl CR DR cR ∧
  (∀ h : ℝ, H ≤ h → Bfe*((⌊κ*h⌋₊ : ℝ)+1)/h < 1/2) ∧
  (∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
    (D.domain ×ˢ Metric.ball 0 (2*D.radius))) ∧
  (∀ s, rawGaussianAmplitudeNorm L D s ≠ ⊤ ∧
    rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (Ctilde*Bfe^s*(s.factorial : ℝ))) ∧
  (∀ Y ∈ D.domain, gaussianTransformedAmplitude L D 0 (Y,0) = 1) ∧
  (∀ n, AnalyticOnNhd ℂ (gaussianNumeratorCoefficient L D n) D.domain ∧
    AnalyticOnNhd ℂ (gaussianExtractedCandidate L D n) D.domain) ∧
  (∀ n Y, Y ∈ D.domain →
    ‖gaussianNumeratorCoefficient L D n Y‖+‖gaussianExtractedCandidate L D n Y‖ ≤
      Cn*Bn^n*(n.factorial : ℝ)) ∧
  (∀ Y ∈ D.domain,
    (∀ u : ℂ, ‖u‖ ≤ τ → ‖gaussianNormalizingW D.phase (Y,u)‖ < 2*D.radius) ∧
    ‖gaussianNormalizingW D.phase (Y,(τ : ℂ))-(τ : ℂ)‖ ≤ Cn*τ^2 ∧
    ‖gaussianNormalizingW D.phase (Y,-(τ : ℂ))+(τ : ℂ)‖ ≤ Cn*τ^2 ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      ((-(τ : ℂ)+(t : ℂ)*(gaussianNormalizingW D.phase (Y,-(τ : ℂ))+(τ : ℂ)))^2).re ≥ τ^2/2 ∧
      ((gaussianNormalizingW D.phase (Y,(τ : ℂ))+
        (t : ℂ)*((τ : ℂ)-gaussianNormalizingW D.phase (Y,(τ : ℂ))))^2).re ≥ τ^2/2)) ∧
  (∀ Y ∈ D.domain, ∀ h : ℝ, 0 < h → ∀ J : ℕ,
    IntervalIntegrable (fun u : ℝ => Complex.exp ((h : ℂ)*D.phase (Y,u))*
      ∑ s ∈ Finset.range (J+1), (h : ℂ)⁻¹^s*gaussianPremorseAmplitude L D s (Y,u)) volume (-τ) τ ∧
    IntervalIntegrable (fun w : ℝ => Complex.exp (-(h : ℂ)*(w : ℂ)^2/2)*
      finiteGaussianAmplitude L D h J Y w) volume (-τ) τ) ∧
  (∀ Y ∈ D.domain, ∀ h : ℝ, H ≤ h →
    let J := ⌊κ*h⌋₊
    let F := fun w : ℂ => Complex.exp (-(h : ℂ)*w^2/2)*finiteGaussianAmplitude L D h J Y w
    premorseIntegral L D h τ J Y-gaussianIntegral L D h τ J Y =
      -(Real.sqrt h/(2*Real.pi) : ℂ)*
        (segmentIntegral F (-(τ : ℂ)) (gaussianNormalizingW D.phase (Y,-(τ : ℂ)))+
          segmentIntegral F (gaussianNormalizingW D.phase (Y,(τ : ℂ))) (τ : ℂ)) ∧
    ‖premorseIntegral L D h τ J Y-gaussianIntegral L D h τ J Y‖ ≤
      Cn*Real.sqrt h*τ^2*Real.exp (-h*τ^2/4) ∧
    Cn*Real.sqrt h*τ^2*Real.exp (-h*τ^2/4) ≤ Cn*Real.exp (-a*h)) ∧
  (∀ Y ∈ D.domain, ∀ h : ℝ, H ≤ h → ∀ K s : ℕ, s ≤ K → (K : ℝ) ≤ cp*h →
    let m := K-s+1
    let f := fun w : ℂ => gaussianTransformedAmplitude L D s (Y,w)
    ENNReal.ofReal ‖(Real.sqrt h/(2*Real.pi) : ℂ)*∫ w : ℝ in -τ..τ,
      Complex.exp (-(h : ℂ)*(w : ℂ)^2/2)*(f w-gaussianTaylor f (2*m) w)‖ ≤
        ENNReal.ofReal (Cn^m*(m.factorial : ℝ)/h^m)*rawGaussianAmplitudeNorm L D s) ∧
  (∀ Y ∈ D.domain, ∀ h : ℝ, 0 < h → ∀ s m : ℕ,
    let f := fun w : ℂ => gaussianTransformedAmplitude L D s (Y,w)
    Integrable (fun w : ℝ => Complex.exp (-(h : ℂ)*(w : ℂ)^2/2)*gaussianTaylor f (2*(m+1)) w) ∧
    (Real.sqrt h/(2*Real.pi) : ℂ)*
      (∫ w : ℝ, Complex.exp (-(h : ℂ)*(w : ℂ)^2/2)*gaussianTaylor f (2*(m+1)) w) =
        (1/Real.sqrt (2*Real.pi) : ℂ)*∑ j ∈ Finset.range (m+1),
          iteratedDeriv (2*j) f 0/((2 : ℂ)^j*(j.factorial : ℂ)*(h : ℂ)^j)) ∧
  (∀ Y ∈ D.domain, ∀ h : ℝ, H ≤ h → ∀ K : ℕ, (K : ℝ) ≤ cp*h →
    (Real.sqrt h/(2*Real.pi))*
      (∑ s ∈ Finset.range (K+1), h⁻¹^s*
        ∫ w : ℝ in {w : ℝ | τ ≤ |w|}, Real.exp (-h*w^2/2)*
          ‖gaussianTaylor (fun z => gaussianTransformedAmplitude L D s (Y,z)) (2*(K-s+1)) w‖) ≤
            Cn*Real.exp (-a*h)) ∧
  (∀ Y ∈ D.domain, ∀ h : ℝ, H ≤ h → ∀ K : ℕ, (K : ℝ) ≤ cp*h → K < ⌊κ*h⌋₊ →
    ‖gaussianIntegral L D h τ ⌊κ*h⌋₊ Y-gaussianIntegral L D h τ K Y‖ ≤
      Cn*Bn^(K+1)*((K+1).factorial : ℝ)/h^(K+1)) ∧
  (∀ Y ∈ D.domain, ∀ h : ℝ, H ≤ h → ∀ K : ℕ, (K : ℝ) ≤ cp*h → K < ⌊κ*h⌋₊ →
    ‖premorseIntegral L D h τ ⌊κ*h⌋₊ Y-
      (1/Real.sqrt (2*Real.pi) : ℂ)*
        ∑ n ∈ Finset.range (K+1), gaussianNumeratorCoefficient L D n Y/(h : ℂ)^n‖ ≤
          Cn*Bn^(K+1)*((K+1).factorial : ℝ)/h^(K+1)+Cn*Real.exp (-a*h)) ∧
  (∀ s m : ℕ, ∀ Y ∈ Ico (densityY νstar) y₀,
    iteratedDeriv (2*m) (fun w => gaussianTransformedAmplitude L D s (Y,w)) 0/
      ((2 : ℂ)^m*(m.factorial : ℂ)) = (fixedAmplitudeCG2Coefficient P p s m (XR Y) : ℂ)) ∧
  (∀ n : ℕ, ∀ Y ∈ Ico (densityY νstar) y₀,
    gaussianNumeratorCoefficient L D n Y = ((PowerSeries.coeff (2*n) (extractionNumerator P p (XR Y)) : ℝ) : ℂ) ∧
    gaussianExtractedCandidate L D n Y = (rawExtractedCoefficient P p n Y : ℂ)) ∧
  (∀ s K : ℕ, ∀ Y ∈ Ico (densityY νstar) y₀,
    (fun h : ℝ => singlePremorseIntegral L D h τ s Y-
      (1/Real.sqrt (2*Real.pi) : ℂ)*∑ m ∈ Finset.range (K+1),
        (fixedAmplitudeCG2Coefficient P p s m (XR Y) : ℂ)/(h : ℂ)^m)
      =O[atTop] (fun h : ℝ => (h : ℂ)⁻¹^(K+1))) ∧
  (∀ n, gaussianExtractedCandidate L D n y₀ = (criticalExtractedCoefficient P p n : ℂ)) ∧
  (∀ g k : ℕ, Stable g p → H ≤ (complexity g p : ℝ) → 1 ≤ k →
    let h : ℝ := complexity g p
    let Y := densityY (2*(k : ℝ)/h)
    let x := XR Y
    let σ := Real.sqrt (h*euler Psi x)
    let J := ⌊κ*h⌋₊
    νstar/2 ≤ (k : ℝ)/h →
    ((x : ℂ)⁻¹^k/(2*(Real.pi : ℂ)*(σ : ℂ))*
      ∫ t : ℝ in -(τ*Real.sqrt h)..(τ*Real.sqrt h),
        Complex.exp (-Complex.I*(k : ℂ)*(t : ℂ)/(σ : ℂ))*
          sourceFiniteModel g p L S Bc Yc κ ((x : ℂ)*Complex.exp (Complex.I*(t : ℂ)/(σ : ℂ))))/
      (markedModel g p Y/Real.pi*x⁻¹^k/σ : ℂ) = premorseIntegral L D h τ J Y ∧
    extractionQ g p k/(markedModel g p Y/Real.pi*x⁻¹^k/σ) = poissonR k/Real.sqrt (2*Real.pi) ∧
    ∀ K : ℕ, (K : ℝ) ≤ cp*h →
      ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k : ℂ)-
        ∑ n ∈ Finset.range (K+1), gaussianExtractedCandidate L D n Y/(h : ℂ)^n‖ ≤
          Cn*Bn^(K+1)*((K+1).factorial : ℝ)/h^(K+1)+Cn*Real.exp (-a*h))

end WP.V5.Task2.HigherOrder.Remaining3
