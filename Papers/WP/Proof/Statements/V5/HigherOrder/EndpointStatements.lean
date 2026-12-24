import Papers.WP.Proof.HigherOrder.V5StrongEndpointGevrey
import Papers.WP.Proof.HigherOrder.V5EndpointLeadingNormalization
import Papers.WP.Proof.HigherOrder.V5PainleveFixedOrder
import Papers.WP.Proof.HigherOrder.V5FixedOrderMarkedComponent
import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.HigherOrder.Endpoint

/-! Exact endpoint and fixed-order components for v5. These statement proposals
retain the actual finite Painleve coefficients and actual pure intersection
numbers. Every unproved paper conclusion is a theorem, never a structure field. -/
noncomputable section
open Set
open scoped BigOperators
namespace WP.V5.Task2.HigherOrder
open WP WP.HigherOrder PowerSeries

/-- Re-expansion of the canonical normalized zero-instanton series in g inverse. -/
def zeroInstantonGSeries : Series :=
  complexityShift 1 (PowerSeries.rescale (1/2 : ℝ) endpointZ)

/-- Bernoulli-polynomial coefficient of log Xi(g) in the source's exact IZ conversion. -/
def pureXiLogSeries : Series := PowerSeries.mk (fun n =>
  if n = 0 then 0 else
    (-1 : ℝ)^(n+1) / ((n : ℝ)*(n+1)) *
      ((bernoulliPolynomialValue (n+1) (-2) : ℝ)/(3:ℝ)^n +
       (bernoulliPolynomialValue (n+1) (-1/2) : ℝ)/(2:ℝ)^n -
       (bernoulliPolynomialValue (n+1) (-5) : ℝ)/(5:ℝ)^n) +
    (1+(3/5 : ℝ)^n)/(n : ℝ))

/-- The d_j are finite re-expansion coefficients, not limit-chosen numbers. -/
def purePsiEndpointSeries : Series := zeroInstantonGSeries * finiteExp pureXiLogSeries

/-- The original multiplicative conversion factor in appC equation FE-Psi-Xi. -/
def pureXi (g : ℕ) : ℝ :=
  Real.rpow 3 (1/4 : ℝ)/(2*Real.sqrt Real.pi) *
    ((4:ℝ)^g*15^(3*g-3)*2^(2*g)*Real.Gamma (3*(g:ℝ)-2)*
      Real.Gamma (2*(g:ℝ)-1/2)) /
    (3^(5*g-5)*Real.Gamma (5*(g:ℝ)-5)*(5*(g:ℝ)-5)*(5*(g:ℝ)-3)*
      Real.rpow External.painleveAction (2*(g:ℝ)-1/2))

/-- A finite inverse-power truncation, including its constant term. -/
def truncation (f : Series) (K : ℕ) (h : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j f / h^j

/-- The full leading normalization and exact algebraic conversion, independently of G1. -/
theorem endpoint_leading_normalization (P : PsiTheory) :
    (∀ g : ℕ, 2 ≤ g →
      External.phiCoefficient g = -(2:ℝ)^g*(zeroInstantonCoefficient g : ℝ) ∧
      Real.pi*pureC P g (List.replicate (3*g-3) 2) =
        External.normalizedZeroInstanton g*pureXi g) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |pureXi g-1| ≤ C/(g:ℝ) ∧
      |External.normalizedZeroInstanton g-1| ≤ C/(g:ℝ) ∧
      |Real.pi*pureC P g (List.replicate (3*g-3) 2)-1| ≤ C/(g:ℝ)) := by
  exact WP.HigherOrder.V5.endpoint_leading_normalization_proved P

/-- Fixed K before constants: no order-uniform or growing-order assertion. -/
theorem fixed_order_endpoint (P : PsiTheory) :
    (∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |Real.pi*pureC P g (List.replicate (3*g-3) 2)-
        truncation purePsiEndpointSeries K g| ≤ C/(g:ℝ)^(K+1)) ∧
    (∀ p K : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |Real.log (exactEndpoint P g p)-
          truncation (finiteLog (endpointSeries p)) K (complexity g p)| +
      |exactEndpoint P g p-truncation (endpointSeries p) K (complexity g p)| ≤
        C/(complexity g p : ℝ)^(K+1)) := by
  exact WP.HigherOrder.V5.fixed_order_endpoint_proved P

/-- The weaker marked component required by sharp extraction: one fixed K. -/
theorem fixed_order_marked (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) (K : ℕ) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      (∀ g : ℕ, H ≤ (complexity g p : ℝ) → ∀ Y ∈ Ico (0:ℝ) y₀,
        |Real.pi*markedF P g p (XR Y)/markedModel g p Y-
          ∑ j ∈ Finset.range (K+1), markedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
          C/(complexity g p : ℝ)^(K+1) ∧
        |Real.log (Real.pi*markedF P g p (XR Y)/markedModel g p Y)-
          ∑ j ∈ Finset.range (K+1), logarithmicMarkedCoefficient P p j Y/
            (complexity g p : ℝ)^j| ≤ C/(complexity g p : ℝ)^(K+1)) ∧
      (∃ (Ω : Set ℂ) (aC LC : ℕ → ℂ → ℂ), IsOpen Ω ∧
        (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω) ∧
        (∀ j : ℕ, j ≤ K → AnalyticOnNhd ℂ (aC j) Ω ∧ AnalyticOnNhd ℂ (LC j) Ω) ∧
        (∀ j : ℕ, j ≤ K → ∀ Y ∈ Icc (0:ℝ) y₀,
          aC j Y = (logarithmicMarkedCoefficient P p j Y : ℂ) ∧
          LC j Y = (markedCoefficient P p j Y : ℂ)) ∧
        (∀ j : ℕ, j ≤ K → ∀ z ∈ Ω, ‖aC j z‖+‖LC j z‖ ≤ C)) := by
  exact WP.HigherOrder.V5.fixed_order_marked_component P p hp K

/-- The complete endpoint lemma, with one c0 before p and all g at least two. -/
theorem endpoint_gevrey (P : PsiTheory) :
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
        |Real.pi*pureC P g (List.replicate (3*g-3) 2)-
          truncation purePsiEndpointSeries K g| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1)) ∧
      (∀ p : ℕ, ∃ Cₚ Bₚ : ℝ, 0 < Cₚ ∧ 0 < Bₚ ∧
        ∀ g K : ℕ, 2 ≤ g → (K:ℝ) ≤ c₀*(g:ℝ) →
          |External.normalizedZeroInstanton g-
            truncation (complexityShift p endpointZ) K (complexity g p)| ≤
              Cₚ*Bₚ^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) ∧
          |Real.log (exactEndpoint P g p)-
              truncation (finiteLog (endpointSeries p)) K (complexity g p)| +
          |exactEndpoint P g p-truncation (endpointSeries p) K (complexity g p)| ≤
              Cₚ*Bₚ^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1)) := by
  exact WP.HigherOrder.V5.endpoint_gevrey_proved P

/-- The fixed-order GIKM input; its constants are allowed to depend on K. -/
theorem painleve_fixed_order (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |External.normalizedZeroInstanton g-
        ∑ j ∈ Finset.range (K+1), (jumpCoefficient j:ℝ)*
          Real.Gamma (2*(g:ℝ)-1/2-(j:ℝ))/Real.Gamma (2*(g:ℝ)-1/2)| ≤
            C/(g:ℝ)^(K+1) := by
  exact WP.HigherOrder.V5.painleve_fixed_order_component K

end WP.V5.Task2.HigherOrder
