import Papers.WP.Proof.HigherOrder.V5FiniteModelPointwiseComparison
import Papers.WP.Proof.HigherOrder.V5SecondTransportComplete
import Papers.WP.Proof.HigherOrder.V5EndpointTransportVanishing
import Papers.WP.Proof.HigherOrder.V5SecondOrderPrefactors
import Papers.WP.Proof.HigherOrder.V5AmplitudeKernelHomogeneity
import Papers.WP.Proof.HigherOrder.V5RetainedMassSizes
import Papers.WP.Proof.HigherOrder.V5RetainedMassFourier
import Papers.WP.Proof.HigherOrder.V5ExtractionFactorizationComplete
import Papers.WP.Proof.HigherOrder.V5CentralPolynomialMoments
import Papers.WP.Proof.HigherOrder.V5ExactEndpointLimit
import Mathlib
import Papers.WP.Proof.HigherOrder.V5SmallIndexComplete
import Papers.WP.Proof.HigherOrder.V5FiniteMarkedLocalComplete
import Papers.WP.Proof.HigherOrder.V5LeadingModelCentralDecay
import Papers.WP.Proof.HigherOrder.V5EndpointFirstComplete
import VersoBlueprint.Attribute
import Papers.WP.Proof.HigherOrder.PoissonCentralPolynomials
import Papers.WP.Proof.Statements.PoissonDefinitions
import Papers.WP.Proof.Volumes.LocalComparisonModel
import Papers.WP.Proof.Volumes.RealCenteredMarkedGenerating

/-! Intermediate source statements with existential analytic continuations
fixed by their actual real traces. No comparison estimate is assumed as data. -/
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder
open WP WP.HigherOrder

/-- A single nonnegative polynomial family for the source's positive marking range. -/
theorem amplitude_kernel_homogeneity (P : PsiTheory) :
    ∃ F : ℕ → List ℕ → PositiveConvolution.KernelPolynomial,
      F 0 [0,0,0] = MvPolynomial.X 0 ∧
      F 1 [1] = MvPolynomial.C (1/8)*MvPolynomial.X 0 ∧
      F 1 [0] = MvPolynomial.C (1/8)*MvPolynomial.X 1 ∧
      ∀ (g : ℕ) (d : List ℕ), Stable g d.length → 1 ≤ d.length →
        PositiveConvolution.BiHomogeneous (F g d) (complexity g d.length)
          (3*(g:ℤ)-3+(d.length:ℤ)-(d.sum:ℤ)) ∧
        (∀ Y ∈ Ico (0:ℝ) y₀,
          shifted P g d Y = PositiveConvolution.evalKernel
            (fun l => realCoeff (fun z => (K Y z)⁻¹) l) (F g d)) ∧
        (∀ (a : ℝ) (v : ℕ → ℝ),
          PositiveConvolution.evalKernel (fun l => a*v l) (F g d) =
            a^(complexity g d.length)*PositiveConvolution.evalKernel v (F g d)) := by
  exact WP.HigherOrder.V5.amplitude_kernel_homogeneity_proved P

/-- The exact retained-mass inequality for every probability sequence. -/
theorem retained_mass_fourier (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : HasSum p 1)
    (θ : ℝ) :
    ‖∑' j : ℕ, (p j:ℂ)*Complex.exp (((j:ℝ)*θ:ℝ)*Complex.I)‖^2 ≤
      1-2*p 0*p 1*(1-Real.cos θ) := by
  exact WP.HigherOrder.V5.retained_mass_fourier_proved p hp hs θ

/-- The actual extraction factorization and both Euler derivative identities. -/
theorem extraction_factorization_complete (g p : ℕ) (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) :
    markedModel g p Y = markedModel g p 0*
      Real.exp ((complexity g p:ℝ)*extractionS (XR Y))*extractionB p (XR Y) ∧
    euler extractionS (XR Y) = Psi (XR Y) ∧
    euler (fun x => Real.log (extractionB p x)) (XR Y) = transportBeta p Y*Psi (XR Y) := by
  exact WP.HigherOrder.V5.extraction_factorization_complete_proved g p Y hY

/-- CE5's analytic leading model is identified by the exact real trace at K=0. -/
theorem leading_model_central_decay (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ c C M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < M₀ ∧
    ∀ g k : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let h : ℝ := complexity g p
      let M := min h (k:ℝ)
      (k:ℝ) = h*Psi x → M₀ ≤ M →
      ∃ J : ℂ → ℂ, IsLocalFiniteMarkedModel P g p k 0 x (2*c*Real.sqrt M) J ∧
        ∀ t : ℝ, |t| ≤ c*Real.sqrt M →
          ‖J ((t:ℂ)*Complex.I)‖ ≤ C*Real.exp (-t^2/4) := by
  exact WP.HigherOrder.V5.leading_model_central_decay_proved P p hp

/-- CE6's pointwise continuation bound retains a loss exponent independent of K. -/
theorem finite_model_pointwise_comparison (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : ℕ) (A₀ : ℝ), 0 < A₀ →
      ∃ C H C₀ : ℝ, 0 < C ∧ 1 < H ∧ 0 < C₀ ∧
      ∀ g k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
      ∀ x ∈ Ioo (0:ℝ) xCritical,
        let h : ℝ := complexity g p
        let M := min h (k:ℝ)
        let T := Real.sqrt (A₀*Real.log h)
        let σ := Real.sqrt (h*euler Psi x)
        (k:ℝ) = h*Psi x → C₀*Real.log h ≤ M →
          ∃ F : ℂ → ℂ, IsLocalFiniteMarkedModel P g p k K x (16*T) F ∧
            ∀ t : ℝ, |t| ≤ T →
              ‖WP.realCenteredMarkedGenerating P g p x k σ ((t:ℂ)*Complex.I)-
                F ((t:ℂ)*Complex.I)‖ ≤ C*Real.rpow h (-((K:ℝ)+1)/2+D*A₀) := by
  exact WP.HigherOrder.V5.finite_model_pointwise_comparison_proved P p hp

/-- The exact central polynomial moments in CG8, including m=0 and m=1. -/
theorem central_polynomial_moments (h k m : ℕ) (hh : 1 ≤ h) :
    poissonOperator (fun z : ℂ × ℂ => (z.1-z.2)^m) h k =
      (h:ℂ)⁻¹^m*(((poissonCentralPolynomial m).eval (k:ℝ):ℝ):ℂ) ∧
    poissonCentralPolynomial 0 = 1 ∧ poissonCentralPolynomial 1 = 0 ∧
    (2 ≤ m → (poissonCentralPolynomial m).natDegree ≤ m/2 ∧
      (poissonCentralPolynomial m).coeff 0 = 0) := by
  exact WP.HigherOrder.V5.central_polynomial_moments_proved h k m hh

/-- The two retained probabilities of the V-law have the source's uniform sizes. -/
theorem retained_mass_sizes (P : PsiTheory) :
    (∀ a b : ℝ, 0 < a → a ≤ b → b < xCritical →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ Icc a b,
        c ≤ 1/(universalV P x).re ∧ 1/(universalV P x).re ≤ C ∧
        c ≤ x/(universalV P x).re ∧ x/(universalV P x).re ≤ C) ∧
    (∃ ε c C : ℝ, 0 < ε ∧ ε < xCritical ∧ 0 < c ∧ 0 < C ∧
      ∀ x ∈ Ioo (0:ℝ) ε, c ≤ 1/(universalV P x).re ∧
        1/(universalV P x).re ≤ C ∧ c*x ≤ x/(universalV P x).re ∧
        x/(universalV P x).re ≤ C*x) := by
  exact WP.HigherOrder.V5.retained_mass_sizes_proved P

/-- The exact endpoint of the genuine marked ratio, before asymptotic matching. -/
theorem exact_endpoint_limit (P : PsiTheory) (g p : ℕ) (hg : 2 ≤ g) (hp : 1 ≤ p) :
    Tendsto (fun Y => Real.pi*markedF P g p (XR Y)/markedModel g p Y)
      (𝓝[<] y₀) (𝓝 (exactEndpoint P g p)) := by
  exact WP.HigherOrder.V5.exact_endpoint_limit_component P g p hg hp

/-- The finite real marked model of CE3. -/
def finiteMarkedRealModel (P : PsiTheory) (g p K : ℕ) (x : ℝ) : ℝ :=
  markedModel g p (inverseY x)/Real.pi*
    realFiniteMarkedFactor P p (complexity g p) K (inverseY x)

/-- Local holomorphic germs suffice; no whole cusp-disk continuation is asserted. -/
theorem finite_marked_model_local (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) (K : ℕ) :
    (∀ g : ℕ, ∀ x ∈ Ico (0:ℝ) xCritical,
      ∃ (r : ℝ) (F : ℂ → ℂ), 0 < r ∧
        AnalyticOnNhd ℂ F (Metric.ball x r) ∧
        ∀ u : ℝ, |u-x| < r → F u = (finiteMarkedRealModel P g p K u:ℂ)) ∧
    (∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ g : ℕ, H ≤ (complexity g p:ℝ) →
      ∀ Y ∈ Ico (0:ℝ) y₀,
      |markedF P g p (XR Y)/finiteMarkedRealModel P g p K (XR Y)-1| ≤
        C/(complexity g p:ℝ)^(K+1)) := by
  exact WP.HigherOrder.V5.finite_marked_model_local_proved P p hp K

/-- The small-index expansions retain L_{p,1}(0), so K must be at least one. -/
theorem small_index_finite_model_expansion (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ g : ℕ, H ≤ (complexity g p:ℝ) →
      let h : ℝ := complexity g p
      let s₁ : ℝ := 2
      let s₂ : ℝ := iteratedDeriv 2 extractionS 0/2
      let d₁ : ℝ := deriv (extractionB p) 0
      ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
        (∀ᶠ u : ℝ in 𝓝 0, F u = (finiteMarkedRealModel P g p K u:ℂ)) ∧
        ∀ k : ℕ, (k:ℝ) ≤ Real.rpow h (1/4:ℝ) →
          |(k.factorial:ℝ)*realCoeff F k/((markedModel g p 0/Real.pi)*(s₁*h)^k)-
            (1+((s₂/s₁^2)*(k:ℝ)*((k:ℝ)-1)+(d₁/s₁)*(k:ℝ)+
              markedCoefficient P p 1 0)/h)| ≤ C*((k:ℝ)+1)^4/h^2 ∧
          |(k.factorial:ℝ)*extractionQ g p k/((markedModel g p 0/Real.pi)*(s₁*h)^k)-
            (1+((s₂/s₁^2)*(k:ℝ)*((k:ℝ)-1)+(d₁/s₁)*(k:ℝ))/h)| ≤
              C*((k:ℝ)+1)^4/h^2 := by
  exact WP.HigherOrder.V5.small_index_finite_model_expansion_proved P p hp K hK

/-- Every first endpoint correction, including the independent harmonic coefficient. -/
theorem endpoint_first_correction (P : PsiTheory) :
    jumpCoefficient 1 = -1/8 ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |Real.pi*pureC P g (List.replicate (3*g-3) 2)-(1-2/(9*(g:ℝ)))| ≤ C/(g:ℝ)^2) ∧
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧
      ∀ g : ℕ, G ≤ g →
        let h : ℝ := complexity g p
        let m := dimension g p
        |Real.pi*pureC P g (List.replicate p 0 ++ List.replicate m 2)-
          (1+((p:ℝ)*(5-(p:ℝ))/15-4/9)/h)| ≤ C/h^2 ∧
        |model g (List.replicate p 0) y₀/
          (Real.Gamma h/(4:ℝ)^g*Real.rpow (2/15:ℝ) (-h)/
            Real.sqrt (2*Real.pi*h*(15/4:ℝ)))-
          (1+(-(p:ℝ)^2/30+4*(p:ℝ)/15-19/180)/h)| ≤ C/h^2 ∧
        |exactEndpoint P g p-(1+firstEndpointConstant p/h)| ≤ C/h^2) := by
  exact WP.HigherOrder.V5.endpoint_first_correction_proved P

/-- Both adjacent prefactors retain the complexity shift h-1, including p=0 genus descent. -/
theorem second_order_prefactors (P : PsiTheory) :
    (∀ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |W P (g-1) (p+2) Y/W P g p Y-(1-alpha p Y/(complexity g p:ℝ))| ≤
        C/(complexity g p:ℝ)^2) ∧
    (∀ p : ℕ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |W P g (p-1) Y/W P g p Y-
        A Y/(complexity g p:ℝ)*(1+(1-transportBeta (p-1) Y)/(complexity g p:ℝ))| ≤
        C/(complexity g p:ℝ)^3) ∧
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |2*W P (g-1) (p+1) Y/W P g p Y-
        2*A Y/(complexity g p:ℝ)*
          (1+(1-transportBeta (p+1) Y-alpha p Y)/(complexity g p:ℝ))| ≤
        C/(complexity g p:ℝ)^3) := by
  exact WP.HigherOrder.V5.second_order_prefactors_proved P

/-- The second transport coefficient, its finite-moment formula and endpoint regularity. -/
theorem second_transport (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    (∀ Y ∈ Icc (0:ℝ) y₀,
      transportGamma p Y = transportBeta p Y^2-transportBeta p Y-
        (∑' d : ℕ, bCoeff Y (d+1)*secondProfile Y ((d+1)::List.replicate p 0))/A Y) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Ico (0:ℝ) y₀,
        |A Y*r Y*deriv (fun v : ℝ => Real.log (markedF P g p (XR v))) Y-
          ((complexity g p:ℝ)+transportBeta p Y+transportGamma p Y/(complexity g p:ℝ))| ≤
            C/(complexity g p:ℝ)^2) ∧
    transportGamma p y₀ = 0 ∧
    (fun Y : ℝ => transportGamma p Y) =O[𝓝[<] y₀] (fun Y => y₀-Y) ∧
    (∃ (Ω : Set ℂ) (γ q : ℂ → ℂ) (C : ℝ), IsOpen Ω ∧ 0 < C ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω) ∧
      AnalyticOnNhd ℂ γ Ω ∧ AnalyticOnNhd ℂ q Ω ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, γ Y = (transportGamma p Y:ℂ)) ∧
      (∀ Y ∈ Ico (0:ℝ) y₀, q Y = (transportGamma p Y/(A Y*r Y):ℂ)) ∧
      (∀ z ∈ Ω, ‖q z‖ ≤ C)) ∧
    (∀ g : ℕ, 2 ≤ g →
      A y₀*W P g (p+1) y₀/((complexity g p:ℝ)*W P g p y₀) =
        1-(p:ℝ)/(5*(complexity g p:ℝ))) := by
  exact WP.HigherOrder.V5.second_transport_proved P p hp

/-- All finite-order transport zeros and one bounded division operation, with no order shrinkage. -/
theorem endpoint_transport_vanishing (P : PsiTheory) :
    (∀ p j : ℕ, 1 ≤ p → 1 ≤ j → transportCoefficient P p j y₀ = 0) ∧
    (∃ (U V : Set ℂ) (γ q : ℕ → ℕ → ℂ → ℂ) (C : ℝ),
      IsOpen U ∧ IsOpen V ∧ V ⊆ U ∧ 0 < C ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ V) ∧
      ∀ p j : ℕ, 1 ≤ p → 1 ≤ j →
        AnalyticOnNhd ℂ (γ p j) U ∧ AnalyticOnNhd ℂ (q p j) V ∧
        (∀ Y ∈ Icc (0:ℝ) y₀, γ p j Y = (transportCoefficient P p j Y:ℂ)) ∧
        (∀ Y ∈ Ico (0:ℝ) y₀, q p j Y = (transportCoefficient P p j Y/(A Y*r Y):ℂ)) ∧
        BddAbove {‖γ p j z‖ | z ∈ U} ∧
        (∀ B : ℝ, 0 ≤ B → (∀ z ∈ U, ‖γ p j z‖ ≤ B) →
          ∀ z ∈ V, ‖q p j z‖ ≤ C*B)) := by
  exact WP.HigherOrder.V5.endpoint_transport_vanishing_proved P

end WP.V5.Task2.HigherOrder
