import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.SourceModelCertificate

/-! Actual normalized Gaussian geometry and finite extraction formulas.
The ordinary geometry specification contains analytic equations, inverse
identities and real traces, but no coefficient norm or remainder estimate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WP.V5.Task2.HigherOrder.Remaining3
open WP WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

/-- Psi(X(Y))>=nuStar/2, with the normalized critical endpoint included. -/
def gaussianParameterSegment (νstar : ℝ) : Set ℝ := Icc (densityY νstar) y₀

def gaussianTiltedParameter (q : ℂ × ℂ → ℂ) (v : ℂ × ℂ) : ℂ :=
  (y₀ : ℂ)-((y₀ : ℂ)-v.1)*q v

/-- The genuine removable second quotient; its axis value is psi''/2. -/
def gaussianSecondQuotient (ψ : ℂ × ℂ → ℂ) (v : ℂ × ℂ) : ℂ :=
  ∫ t : ℝ in (0)..1,
    ((1-t : ℝ) : ℂ)*iteratedDeriv 2 (fun u : ℂ => ψ (v.1,u)) ((t : ℂ)*v.2)

def gaussianNormalizingW (ψ : ℂ × ℂ → ℂ) (v : ℂ × ℂ) : ℂ :=
  v.2*Complex.sqrt (-2*gaussianSecondQuotient ψ v)

/-- Ordinary common critical/compact normalized geometry. In particular, the
interior complex traces use the same actual S/Bc/Yc source germs. These fields
specify ordinary objects; no G1, Cauchy, Gaussian-error or overlap bound occurs. -/
structure GaussianOrdinaryData (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ) (νstar : ℝ) where
  domain : Set ℂ
  radius : ℝ
  invSqrtVariance : ℂ → ℂ
  scaledMean : ℂ → ℂ
  invDensity : ℂ → ℂ
  q : ℂ × ℂ → ℂ
  phase : ℂ × ℂ → ℂ
  amplitudeRatio : ℂ × ℂ → ℂ
  morseInverse : ℂ × ℂ → ℂ
  domain_open : IsOpen domain
  domain_convex : Convex ℝ domain
  domain_subset : domain ⊆ Ω
  covers_segment : ∀ Y ∈ gaussianParameterSegment νstar, (Y : ℂ) ∈ domain
  radius_pos : 0 < radius
  variance_analytic : AnalyticOnNhd ℂ invSqrtVariance domain
  mean_analytic : AnalyticOnNhd ℂ scaledMean domain
  density_analytic : AnalyticOnNhd ℂ invDensity domain
  variance_critical : invSqrtVariance y₀ = 0
  mean_critical : scaledMean y₀ = ((5/2 : ℝ)*y₀/Real.sqrt (5*y₀^2) : ℂ)
  density_critical : invDensity y₀ = 0
  q_analytic : AnalyticOnNhd ℂ q (domain ×ˢ Metric.ball 0 (4*radius))
  phase_analytic : AnalyticOnNhd ℂ phase (domain ×ˢ Metric.ball 0 (4*radius))
  ratio_analytic : AnalyticOnNhd ℂ amplitudeRatio (domain ×ˢ Metric.ball 0 (4*radius))
  inverse_analytic : AnalyticOnNhd ℂ morseInverse (domain ×ˢ Metric.ball 0 (4*radius))
  normalizer_analytic : AnalyticOnNhd ℂ (gaussianNormalizingW phase)
    (domain ×ˢ Metric.ball 0 (4*radius))
  axis_normalization : ∀ Y ∈ domain,
    q (Y,0) = 1 ∧ phase (Y,0) = 0 ∧ deriv (fun u => phase (Y,u)) 0 = 0 ∧
    iteratedDeriv 2 (fun u => phase (Y,u)) 0 = -1 ∧ amplitudeRatio (Y,0) = 1 ∧
    gaussianSecondQuotient phase (Y,0) = -(1/2 : ℂ) ∧
    morseInverse (Y,0) = 0 ∧ deriv (fun w => morseInverse (Y,w)) 0 = 1 ∧
    gaussianNormalizingW phase (Y,0) = 0 ∧
    deriv (fun u => gaussianNormalizingW phase (Y,u)) 0 = 1
  fold_equation : ∀ Y ∈ domain, ∀ u : ℂ, ‖u‖ < 4*radius →
    q (Y,u) ≠ 0 ∧ q (Y,u) ∈ Complex.slitPlane ∧
    X (gaussianTiltedParameter q (Y,u)) = X Y*Complex.exp (Complex.I*u*invSqrtVariance Y) ∧
    gaussianTiltedParameter q (Y,u) ∈ Ω ∧
    phase (Y,u) = u^2*gaussianSecondQuotient phase (Y,u)
  interior_trace : ∀ Y ∈ Ico (densityY νstar) y₀,
    invSqrtVariance Y = ((Real.sqrt (euler Psi (XR Y)))⁻¹ : ℂ) ∧
    scaledMean Y = (Psi (XR Y)/Real.sqrt (euler Psi (XR Y)) : ℂ) ∧
    invDensity Y = ((Psi (XR Y))⁻¹ : ℂ) ∧
    ∀ u : ℂ, ‖u‖ < 4*radius →
      let z := (XR Y : ℂ)*Complex.exp (Complex.I*u*invSqrtVariance Y)
      z ∈ U ∧ gaussianTiltedParameter q (Y,u) = Yc z ∧
      phase (Y,u) = S z-S (XR Y)-Complex.I*u*scaledMean Y ∧
      amplitudeRatio (Y,u) = Bc z/Bc (XR Y)
  inverse_equations : ∀ Y ∈ domain, ∀ w : ℂ, ‖w‖ < 2*radius →
    ‖morseInverse (Y,w)‖ < 4*radius ∧ ‖gaussianNormalizingW phase (Y,w)‖ < 4*radius ∧
    gaussianNormalizingW phase (Y,morseInverse (Y,w)) = w ∧
    morseInverse (Y,gaussianNormalizingW phase (Y,w)) = w ∧
    phase (Y,morseInverse (Y,w)) = -w^2/2

variable {p : ℕ} {Ω U : Set ℂ} {S Bc Yc : ℂ → ℂ} {νstar : ℝ}

/-- The source pre-Morse amplitude, using the unchanged finite marked coefficients. -/
def gaussianPremorseAmplitude (L : ℕ → ℂ → ℂ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (s : ℕ) (v : ℂ × ℂ) : ℂ :=
  D.amplitudeRatio v*L s (gaussianTiltedParameter D.q v)

/-- The actual transformed source amplitude, including the Jacobian of U. -/
def gaussianTransformedAmplitude (L : ℕ → ℂ → ℂ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (s : ℕ) (v : ℂ × ℂ) : ℂ :=
  gaussianPremorseAmplitude L D s (v.1,D.morseInverse v)*
    deriv (fun w => D.morseInverse (v.1,w)) v.2

def rawGaussianAmplitudeNorm (L : ℕ → ℂ → ℂ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (s : ℕ) : ℝ≥0∞ :=
  ⨆ Y ∈ D.domain, ⨆ w ∈ Metric.ball (0 : ℂ) (2*D.radius),
    ENNReal.ofReal ‖gaussianTransformedAmplitude L D s (Y,w)‖

/-- Finite coefficients from the even real Gaussian moments: (2m-1)!!/(2m)!=1/(2^m*m!). -/
def gaussianNumeratorCoefficient (L : ℕ → ℂ → ℂ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (n : ℕ) (Y : ℂ) : ℂ :=
  ∑ s ∈ Finset.range (n+1),
    iteratedDeriv (2*(n-s)) (fun w => gaussianTransformedAmplitude L D s (Y,w)) 0/
      ((2 : ℂ)^(n-s)*((n-s).factorial : ℂ))

/-- The actual fixed-s term of CG2, before summing the finite marked amplitude orders. -/
def fixedMarkedTaylorMonomial (P : PsiTheory) (p s q : ℕ) (x : ℝ) : Polynomial ℝ :=
  Polynomial.monomial q (((euler^[q]) (fun x => markedCoefficient P p s (inverseY x)) x)/
    ((q.factorial : ℝ)*Real.sqrt (euler Psi x)^q))

def fixedAmplitudeCG2Coefficient (P : PsiTheory) (p s m : ℕ) (x : ℝ) : ℝ :=
  gaussianFunctional (∑ n ∈ Finset.range (2*m+1),
    extractionExpPolynomial p x n*fixedMarkedTaylorMonomial P p s (2*m-n) x)

/-- The actual formal quotient by the exact Poisson-density expansion. -/
def gaussianExtractedCandidate (L : ℕ → ℂ → ℂ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (n : ℕ) (Y : ℂ) : ℂ :=
  PowerSeries.coeff n (PowerSeries.mk (fun j => gaussianNumeratorCoefficient L D j Y)*
    (PowerSeries.mk (fun j => ((PowerSeries.coeff j poissonStirlingSeries : ℝ) : ℂ)*D.invDensity Y^j))⁻¹)

def finiteGaussianAmplitude (L : ℕ → ℂ → ℂ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (h : ℝ) (J : ℕ) (Y w : ℂ) : ℂ :=
  ∑ s ∈ Finset.range (J+1), (h : ℂ)⁻¹^s*gaussianTransformedAmplitude L D s (Y,w)

def gaussianIntegral (L : ℕ → ℂ → ℂ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (h τ : ℝ) (J : ℕ) (Y : ℂ) : ℂ :=
  (Real.sqrt h/(2*Real.pi) : ℂ)*∫ w : ℝ in -τ..τ,
    Complex.exp (-(h : ℂ)*(w : ℂ)^2/2)*finiteGaussianAmplitude L D h J Y w

def premorseIntegral (L : ℕ → ℂ → ℂ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (h τ : ℝ) (J : ℕ) (Y : ℂ) : ℂ :=
  (Real.sqrt h/(2*Real.pi) : ℂ)*∫ u : ℝ in -τ..τ,
    Complex.exp ((h : ℂ)*D.phase (Y,u))*
      ∑ s ∈ Finset.range (J+1), (h : ℂ)⁻¹^s*gaussianPremorseAmplitude L D s (Y,u)

def singlePremorseIntegral (L : ℕ → ℂ → ℂ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (h τ : ℝ) (s : ℕ) (Y : ℂ) : ℂ :=
  (Real.sqrt h/(2*Real.pi) : ℂ)*∫ u : ℝ in -τ..τ,
    Complex.exp ((h : ℂ)*D.phase (Y,u))*gaussianPremorseAmplitude L D s (Y,u)

def segmentIntegral (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ t : ℝ in (0)..1, f (a+(t : ℂ)*(b-a))*(b-a)

def gaussianTaylor (f : ℂ → ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  ∑ m ∈ Finset.range N, WP.coeff f m*w^m

def poissonR (k : ℕ) : ℝ := Real.sqrt (2*Real.pi*k)*poissonCenter k

/-- The original saddle lattice; genus changes h through its actual admissible values. -/
def latticeCuspIndex (p : ℕ) (Y : ℝ) (g : ℕ) : ℕ :=
  ⌊(complexity g p : ℝ)*Psi (XR Y)⌋₊

def latticeParameter (p : ℕ) (Y : ℝ) (g : ℕ) : ℝ :=
  densityY (2*(latticeCuspIndex p Y g : ℝ)/(complexity g p : ℝ))

end WP.V5.Task2.HigherOrder.Remaining3
