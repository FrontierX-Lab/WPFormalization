import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr2.CriticalFourierStatements
import Papers.WP.Proof.Volumes.MarkedFourierBounds
import Papers.WP.Proof.Volumes.PlanarInverse
import Papers.WP.Proof.Statements.V5.HigherOrder.ConsequenceStatements
import Papers.WP.Proof.Statements.Boundary
import Papers.WP.Proof.Statements.CuspLocalLimit
import Papers.WP.Proof.Statements.V5.Foundations.WalkStatements
import Papers.WP.Proof.Statements.LogarithmicComparison
import Papers.WP.Proof.Statements.V5.HigherOrder.EndpointStatements

/-! Coefficient laws, Fourier bounds and endpoint estimates on the realized theory. -/

open Set Filter MeasureTheory Asymptotics
open scoped _root_.Topology
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

namespace WP.V5.Task2.HigherOrder.Repr2
open WP.HigherOrder

theorem actual_critical_fourier_complete :
    (∃ δ ε₀ Cδ : ℝ, 0 < δ ∧ δ < Real.pi ∧ 0 < ε₀ ∧ ε₀ < 1/2 ∧ 0 < Cδ ∧
      Cδ*Real.sqrt ε₀ < 1 ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ θ : ℝ, |θ| ≤ δ →
        planarCircleRatio jointTheory (xCritical*(1-ε)) θ ≤
          Real.rpow (1+θ^2/(4*ε^2)) (-1/8:ℝ)) ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
        planarCircleRatio jointTheory (xCritical*(1-ε)) θ ≤ Cδ*Real.sqrt ε) ∧
      (∀ h : ℕ, 16 ≤ h → ∀ t : ℝ,
        Real.rpow (1+t^2/(4*(h:ℝ))) (-(h:ℝ)/8) ≤
          Real.rpow (1+t^2/64) (-2:ℝ)) ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p → 16 ≤ complexity g p →
        ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ t : ℝ,
          |ε*t/Real.sqrt (complexity g p:ℝ)| ≤ δ →
          markedCircleRatio jointTheory g p (xCritical*(1-ε))
            (ε*t/Real.sqrt (complexity g p:ℝ)) ≤ Real.rpow (1+t^2/64) (-2:ℝ)) ∧
      (∀ h : ℕ, 16 ≤ h → ∀ ε ∈ Ioc (0:ℝ) ε₀,
        IntegrableOn (fun θ : ℝ => planarCircleRatio jointTheory (xCritical*(1-ε)) θ^h)
          {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi} ∧
        Real.sqrt (h:ℝ)/ε*
          (∫ θ in {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi},
            planarCircleRatio jointTheory (xCritical*(1-ε)) θ^h) ≤
          2*Real.pi*Real.sqrt (h:ℝ)*Cδ^h*Real.rpow ε ((h:ℝ)/2-1)) ∧
      (∀ ζ : ℝ, 0 < ζ → ∃ H : ℕ, 16 ≤ H ∧ ∀ h : ℕ, H ≤ h →
        ∀ ε ∈ Ioc (0:ℝ) ε₀,
          2*Real.pi*Real.sqrt (h:ℝ)*Cδ^h*Real.rpow ε ((h:ℝ)/2-1) ≤ ζ)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < xCritical →
      ∃ c : ℝ, 0 < c ∧ ∀ g p : ℕ, 1 ≤ p → Stable g p →
        ∀ x ∈ Icc a b, ∀ θ : ℝ, |θ| ≤ Real.pi →
          markedCircleRatio jointTheory g p x θ ≤ Real.exp (-c*(complexity g p:ℝ)*θ^2)) ∧
    (∃ η c : ℝ, 0 < η ∧ η < xCritical ∧ 0 < c ∧
      ∀ g p : ℕ, 1 ≤ p → Stable g p → ∀ x ∈ Ioo (0:ℝ) η,
        ∀ θ : ℝ, |θ| ≤ Real.pi →
          markedCircleRatio jointTheory g p x θ ≤ Real.exp (-c*(complexity g p:ℝ)*x*θ^2)) :=
  WP.V5.Task2.HigherOrder.Repr2.critical_fourier_complete jointTheory

end WP.V5.Task2.HigherOrder.Repr2

namespace WP

theorem actual_marked_generating_circle_domination :
    ∀ (g p:ℕ) (_hp :1 ≤ p)
    (_hs :Stable g p) (x:ℝ) (_hx :x ∈ Ioo (0:ℝ) xCritical) (z:ℂ) (_hz :‖z‖=x),
    ‖iteratedDeriv p (Phi jointTheory g) z/iteratedDeriv p (Phi jointTheory g) (x:ℂ)‖≤
      ‖universalV jointTheory z/universalV jointTheory (x:ℂ)‖^(complexity g p) :=
  WP.marked_generating_circle_domination jointTheory

end WP

namespace WP.PositiveConvolution

theorem actual_planarThird_ofReal :
    ∀ (x:ℝ) (_hx :x ∈ Ico (0:ℝ) xCritical),
    iteratedDeriv 3 (Phi jointTheory 0) (x:ℂ)=Complex.ofReal ((a (inverseY x))⁻¹) :=
  WP.PositiveConvolution.planarThird_ofReal jointTheory

end WP.PositiveConvolution

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_coefficient_law_endpoint_scales :
    (fun x : ℝ => (universalV jointTheory x).re-1-x) =O[𝓝[>] (0:ℝ)] (fun x => x^2) ∧
    (∀ j : ℕ, j ≤ 2 → (fun x : ℝ => ((euler^[j]) Psi) x-2*x)
      =O[𝓝[>] (0:ℝ)] (fun x => x^2)) ∧
    (fun x : ℝ => Psi x/(5/(4*(1-x/xCritical)))-1)
      =O[𝓝[<] xCritical] (fun x => Real.sqrt (1-x/xCritical)) ∧
    (fun x : ℝ => euler Psi x/(5/(4*(1-x/xCritical)^2))-1)
      =O[𝓝[<] xCritical] (fun x => Real.sqrt (1-x/xCritical)) ∧
    (fun x : ℝ => ((euler^[2]) Psi) x)
      =O[𝓝[<] xCritical] (fun x => (1-x/xCritical)⁻¹^3) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < xCritical →
      (∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc a b, |((euler^[m]) Psi) x| ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc a b, c ≤ euler Psi x)) :=
  WP.V5.Task2.HigherOrder.coefficient_law_endpoint_scales jointTheory

end WP.V5.Task2.HigherOrder

namespace WP

theorem actual_positive_convolution :
    ∀ (g p : ℕ) (_hp : 1 ≤ p) (_hst : Stable g p),
    (∀ x ∈ Set.Ico 0 xCritical, universalV jointTheory x = ((a (inverseY x))⁻¹ : ℝ) ∧
      iteratedDeriv p (Phi jointTheory g) x =
        universalV jointTheory x^(complexity g p)*convolutionR jointTheory g p x) ∧
    (∀ j, 0 ≤ realCoeff (convolutionR jointTheory g p) j) ∧
    (∀ z : ℂ, ‖z‖ < xCritical →
      HasSum (fun j => coeff (convolutionR jointTheory g p) j*z^j)
        (convolutionR jointTheory g p z)) :=
  WP.positive_convolution jointTheory

end WP

namespace WP

theorem actual_point_mass_bound :
    ∀ (c₀ : ℝ) (_hc : 0 < c₀),
    ∃ C : ℝ, 0 < C ∧ ∀ h h' : ℕ, 1 ≤ h → 16 ≤ h' → c₀*h ≤ h' →
    ∀ x ∈ Set.Ioo 0 xCritical, ∀ R : ℂ → ℂ,
      AnalyticOnNhd ℂ R (Metric.ball 0 xCritical) →
      (∀ j, 0 ≤ realCoeff R j ∧ (coeff R j).im = 0) → 0 < (R x).re → (R x).im = 0 →
      (∀ z : ℂ, ‖z‖ < xCritical → HasSum (fun j => coeff R j*z^j) (R z)) →
      ∀ j : ℕ,
        realCoeff (fun z => universalV jointTheory z^h'*R z) j*x^j /
          (universalV jointTheory x^h'*R x).re ≤ C/Real.sqrt (h*euler Psi x) :=
  WP.point_mass_bound jointTheory

end WP

namespace WP

theorem actual_cusp_local_limit :
    ∀ (p : ℕ) (_hp : 1 ≤ p)
    (gs : ℕ → ℕ) (xs : ℕ → ℝ) (ks : ℕ → ℕ) (u : ℝ)
    (_hg : Tendsto gs atTop atTop) (_hx : ∀ j, xs j ∈ Set.Ioo 0 xCritical)
    (_hmu : Tendsto (fun j => complexity (gs j) p*Psi (xs j)) atTop atTop)
    (_hu : Tendsto (fun j => ((ks j : ℝ)-complexity (gs j) p*Psi (xs j)) /
      Real.sqrt (complexity (gs j) p*euler Psi (xs j))) atTop (𝓝 u)),
    Tendsto (fun j => Real.sqrt (complexity (gs j) p*euler Psi (xs j))*
      cuspMass jointTheory (gs j) p (ks j) (xs j)) atTop
      (𝓝 (Real.exp (-u^2/2)/Real.sqrt (2*Real.pi))) :=
  WP.cusp_local_limit jointTheory

end WP

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_first_extracted_critical_complete :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    extractedCoefficient jointTheory p 1 y₀ = -(p:ℝ)^2/8+p/2-37/60 ∧
    extractedCoefficient jointTheory 1 1 y₀ = -29/120 ∧
    (∀ m : ℕ, 2 ≤ m →
      Tendsto (fun x : ℝ => ((euler^[m]) extractionS) x/
        (Real.sqrt (euler Psi x))^m) (𝓝[<] xCritical)
        (𝓝 (Real.rpow (5/4:ℝ) (1-(m:ℝ)/2)*((m-1).factorial:ℝ)))) ∧
    (∀ m : ℕ, 1 ≤ m →
      Tendsto (fun x : ℝ => ((euler^[m]) (fun t => Real.log (extractionB p t))) x/
        (Real.sqrt (euler Psi x))^m) (𝓝[<] xCritical)
        (𝓝 (-(p:ℝ)/4*((m-1).factorial:ℝ)*Real.rpow (5/4:ℝ) (-(m:ℝ)/2)))) :=
  WP.V5.Task2.HigherOrder.first_extracted_critical_complete jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.Foundations

theorem actual_mass_weighted_terminal_expectation :
    ∀ (Y : ℝ)
    (_hY : Y ∈ Icc 0 y₀) (x : ComparisonState),
    massTerminalExpectation Y x.rank (fun q => ratio jointTheory q.genus q.degrees Y) x ≤
      ratio jointTheory x.genus x.degrees Y :=
  WP.V5.Task2.Foundations.mass_weighted_terminal_expectation jointTheory

end WP.V5.Task2.Foundations

namespace WP.V5.Task2.Foundations

theorem actual_no_exponential_record_growth :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioc (0:ℝ) c₀,
      Filter.limsup (fun h : ℕ => Real.log (clippedComplexityMaximum jointTheory c h)/(h:ℝ))
        atTop ≤ 0 :=
  WP.V5.Task2.Foundations.no_exponential_record_growth jointTheory

end WP.V5.Task2.Foundations

namespace WP

theorem actual_logarithmic_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 1 ≤ g → ∀ k : ℕ, k ≤ 3*g-2 →
      |logComparisonG jointTheory g k-(g : ℝ)*logDegreeProfile ((k : ℝ)/g)| ≤ C*Real.sqrt g :=
  WP.logarithmic_comparison jointTheory

end WP

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_endpoint_leading_normalization :
    (∀ g : ℕ, 2 ≤ g →
      External.phiCoefficient g = -(2:ℝ)^g*(zeroInstantonCoefficient g : ℝ) ∧
      Real.pi*pureC jointTheory g (List.replicate (3*g-3) 2) =
        External.normalizedZeroInstanton g*pureXi g) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |pureXi g-1| ≤ C/(g:ℝ) ∧
      |External.normalizedZeroInstanton g-1| ≤ C/(g:ℝ) ∧
      |Real.pi*pureC jointTheory g (List.replicate (3*g-3) 2)-1| ≤ C/(g:ℝ)) :=
  WP.V5.Task2.HigherOrder.endpoint_leading_normalization jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_fixed_order_endpoint :
    (∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |Real.pi*pureC jointTheory g (List.replicate (3*g-3) 2)-
        truncation purePsiEndpointSeries K g| ≤ C/(g:ℝ)^(K+1)) ∧
    (∀ p K : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |Real.log (exactEndpoint jointTheory g p)-
          truncation (finiteLog (endpointSeries p)) K (complexity g p)| +
      |exactEndpoint jointTheory g p-truncation (endpointSeries p) K (complexity g p)| ≤
        C/(complexity g p : ℝ)^(K+1)) :=
  WP.V5.Task2.HigherOrder.fixed_order_endpoint jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_endpoint_gevrey :
    ∃ c₀ C B : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < B ∧
      (∀ g K : ℕ, 2 ≤ g → (K:ℝ) ≤ c₀*(g:ℝ) →
        |External.normalizedZeroInstanton g-
          ∑ j ∈ Finset.range (K+1), (jumpCoefficient j:ℝ)*
            Real.Gamma (2*(g:ℝ)-1/2-(j:ℝ))/Real.Gamma (2*(g:ℝ)-1/2)| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ∧
        |External.normalizedZeroInstanton g-truncation zeroInstantonGSeries K g| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ∧
        |External.normalizedZeroInstanton g-truncation endpointZ K (2*(g:ℝ)-2)| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ∧
        |Real.pi*pureC jointTheory g (List.replicate (3*g-3) 2)-
          truncation purePsiEndpointSeries K g| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1)) ∧
      (∀ p : ℕ, ∃ Cₚ Bₚ : ℝ, 0 < Cₚ ∧ 0 < Bₚ ∧
        ∀ g K : ℕ, 2 ≤ g → (K:ℝ) ≤ c₀*(g:ℝ) →
          |External.normalizedZeroInstanton g-
            truncation (complexityShift p endpointZ) K (complexity g p)| ≤
              Cₚ*Bₚ^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) ∧
          |Real.log (exactEndpoint jointTheory g p)-
              truncation (finiteLog (endpointSeries p)) K (complexity g p)| +
          |exactEndpoint jointTheory g p-truncation (endpointSeries p) K (complexity g p)| ≤
              Cₚ*Bₚ^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1)) :=
  WP.V5.Task2.HigherOrder.endpoint_gevrey jointTheory

end WP.V5.Task2.HigherOrder
