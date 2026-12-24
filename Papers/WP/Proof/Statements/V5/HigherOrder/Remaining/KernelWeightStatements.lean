import Papers.WP.Proof.HigherOrder.V5KernelWeightMetadata
import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourCoefficientMajorantStatements

/-! The common kernel, child-weight, shift and counting bounds used in both
polynomial majorant arguments. All children and finite shifts below are the
actual expressions, rather than a family of summands satisfying desired bounds. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder.Remaining
open WP WP.HigherOrder

/-- The exact finite product of source rational shift denominators. -/
def rationalShiftProduct (factors : List (ℝ × ℕ)) : RSeries :=
  (factors.map (fun ca => ((1-PowerSeries.C ca.1*PowerSeries.X)⁻¹)^ca.2)).prod

def shiftExponent (factors : List (ℝ × ℕ)) : ℕ := (factors.map Prod.snd).sum

/-- FE-geom, FE-small, FE-moment and all four elementary source weight clauses
hold jointly on one complex neighborhood with one C0, rho and M. The b_d sum
starts at d=1. Constants precede every order, state and shift. -/
theorem kernel_moments_children_shifts_counts (P : PsiTheory) :
    ∃ (Ω : Set ℂ) (ρ C0 Amax : ℝ) (M : ℕ),
      PolynomialKernelControl P Ω ρ C0 Amax ∧ 1 ≤ C0 ∧
      2 ≤ M ∧ Real.exp (2/(M : ℝ)) < ρ ∧
      Summable (fun n : ℕ => ρ⁻¹^n*Real.exp (2*((n : ℝ)+1)/(M : ℝ))) ∧
      0 < polynomialMomentConstant ρ C0 M ∧
      PolynomialMomentControl Ω M (polynomialMomentConstant ρ C0 M) ∧
      (∀ i j t l k : ℕ, ∀ d : List ℕ, i ≤ j → k < d.length → 1 ≤ t+d[k]!+l →
        profileOrderWeight (M : ℝ) i (mergerProfile t d l k) ≤
          profileOrderWeight (M : ℝ) j (t::d)+l) ∧
      (∀ i j t l u : ℕ, ∀ d : List ℕ, i ≤ j → u < t+l-1 →
        profileOrderWeight (M : ℝ) i (contractionProfile t d l u) ≤
          profileOrderWeight (M : ℝ) j (t::d)+l) ∧
      (∀ i j t l u : ℕ, ∀ d : List ℕ, ∀ I : Finset ℕ, i ≤ j → u < t+l-1 →
        profileOrderWeight (M : ℝ) i ((t+l-2-u)::selectedNat d I) ≤
          profileOrderWeight (M : ℝ) j (t::d)+l) ∧
      (∀ i j p q r : ℕ, q ≤ p+r → i+r ≤ j →
        scalarOrderWeight (M : ℝ) i q ≤ scalarOrderWeight (M : ℝ) j p) ∧
      (∀ i j p d : ℕ, i ≤ j →
        profileOrderWeight (M : ℝ) i (d::List.replicate p 0) ≤
          scalarOrderWeight (M : ℝ) j p+d+1) ∧
      (∀ i j p : ℕ, 1 ≤ p → i ≤ j →
        profileOrderWeight (M : ℝ) i (1::List.replicate (p-1) 0) ≤
          scalarOrderWeight (M : ℝ) j p+1) ∧
      (∀ i j p : ℕ, i ≤ j → scalarOrderWeight (M : ℝ) i (p+2) ≤
        scalarOrderWeight (M : ℝ) j p+2) ∧
      (∀ factors : List (ℝ × ℕ), ∀ c0 : ℝ, 0 ≤ c0 →
        (∀ ca ∈ factors, |ca.1| ≤ c0) → ∀ q : ℕ,
        |PowerSeries.coeff q (rationalShiftProduct factors)| ≤
          (((shiftExponent factors+q : ℕ) : ℝ)*c0)^q/(q.factorial : ℝ)) ∧
      (∀ factors : List (ℝ × ℕ), ∀ j r i q : ℕ,
        1 ≤ j → r+i+q = j → shiftExponent factors ≤ r+i →
        (∀ ca ∈ factors, |ca.1| ≤ (max 1 r : ℕ)) →
        ∀ S : ℝ, (j : ℝ) ≤ S →
        |PowerSeries.coeff q (rationalShiftProduct factors)| ≤ S^(2*q)/(q.factorial : ℝ)) ∧
      (∀ j t : ℕ, ∀ d : List ℕ,
        (∑ k ∈ Finset.range d.length, (2*(d[k]! : ℝ)+1)) ≤
          2*profileOrderWeight (M : ℝ) j (t::d)) ∧
      (∀ j t l : ℕ, ∀ d : List ℕ, ((t+l-1 : ℕ) : ℝ) ≤
        profileOrderWeight (M : ℝ) j (t::d)+l) ∧
      (∀ j : ℕ, ∀ d : List ℕ, (d.sum : ℝ) ≤ profileOrderWeight (M : ℝ) j d) ∧
      (∀ p j g s r : ℕ, ∀ d : List ℕ, 1 ≤ p → r = 2*g+s →
        1 ≤ r → r ≤ j → (d.length = s+1 ∨ d.length = s+2) →
        Stable g d.length → ∀ z ∈ Ω,
        (Nat.choose (p-1) s : ℝ)*‖WP.Analysis.complexSmallW P kernelReferenceRoot g d z‖ ≤
          C0^r*(p : ℝ)^s*Real.Gamma (r : ℝ)/(s.factorial : ℝ) ∧
        C0^r*(p : ℝ)^s*Real.Gamma (r : ℝ)/(s.factorial : ℝ) ≤ C0^r*((p+r : ℕ) : ℝ)^r ∧
        C0^r*((p+r : ℕ) : ℝ)^r ≤ C0^r*scalarOrderWeight (M : ℝ) j p^r) := by
  exact WP.HigherOrder.V5.kernel_moments_children_shifts_counts_proved P

end WP.V5.Task2.HigherOrder.Remaining
