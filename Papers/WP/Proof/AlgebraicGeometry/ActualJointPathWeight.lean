import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.PathSumStatements
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseActual

/-! The complete degree-path estimate at the actual joint intersection theory. -/

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

namespace WP.V5.Task2.HigherOrder.Remaining2

open Set Filter
open scoped _root_.Topology BigOperators ENNReal
open WP WP.HigherOrder WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining

theorem joint_exponential_degree_path_sum (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius) :
    ∃ (Ω : Set ℂ) (C0 Amax C C1 : ℝ),
      PolynomialKernelControl jointTheory Ω kernelReferenceRadius C0 Amax ∧
      1 ≤ C ∧ C0 ≤ C ∧ C1 = 3*C ∧
      ∀ M : ℕ, 2 ≤ M → 2*(σ1-σ0) ≤ (M : ℝ) →
      let norms := rawPathCoefficientSup jointTheory Ω σ0 σ1 M
      (∀ row, norms 0 row = 1) ∧
      (∀ d : List ℕ, ∀ z ∈ Ω,
        ComplexCanonical.profileCoefficient jointTheory kernelReferenceRoot z d 0 = 1) ∧
      (∀ tail : List ℕ, ∀ t k other : ℕ, other < tail.length → ∀ z ∈ Ω,
        Summable (fun l => ‖mergerChildSummand jointTheory z tail t k other l‖)) ∧
      (∀ tail : List ℕ, ∀ t k : ℕ, ∀ z ∈ Ω,
        Summable (fun l => ‖nonseparatingChildSummand jointTheory z tail t k l‖)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ a ∈ Ioc (0 : ℝ) (σ1-σ0),
        ∀ k q : ℕ, ∀ role : LinearAllocation, scalarOrder role+k+q = j-1 →
        let i := scalarOrder role
        let aprime := a*(k : ℝ)/j
        (k = 0 → aprime = 0) ∧
        (0 < k → aprime ∈ Ioc (0 : ℝ) (σ1-σ0) ∧
          (M : ℝ)*k/aprime = (M : ℝ)*j/a) ∧
        (∀ d : List ℕ, 1 ≤ d.length → ∀ pivot : ℕ, pivot < d.length → ∀ z ∈ Ω,
          ENNReal.ofReal ‖allocatedLinearTerm jointTheory z d pivot k q role‖ ≤
            ENNReal.ofReal (C*(2*(d.sum : ℝ)+d.length+1)*
              pathWeight M d.length j a^k*Real.exp (a/(M : ℝ))*
              pathWeight M d.length j a^i*
              ((a/(M : ℝ))^q*pathWeight M d.length j a^q/(q.factorial : ℝ))*
              Real.exp ((σ0+aprime)*d.sum))*norms k .profile*scalarSupProduct norms role) ∧
        (∀ d : List ℕ, 1 ≤ d.length → ∀ v dir n, IsDegreePath v dir n d → ∀ z ∈ Ω,
          n = d.sum ∧ (∀ s < n, (v s).sum = s) ∧
          ENNReal.ofReal (allocatedPathNorm jointTheory z v dir n k q role) ≤
            ENNReal.ofReal (C*((d.sum : ℝ)+d.length+1)*Real.exp ((σ0+aprime)*d.sum)*
              Real.exp (a/(M : ℝ))*(a/(M : ℝ))^q/(q.factorial : ℝ)*
                pathWeight M d.length j a^(j-1))*norms k .profile*scalarSupProduct norms role) ∧
        (∀ p : ℕ, 1 ≤ p → ∀ D : ℝ, 0 ≤ D →
          (D+p+1)*Real.exp (-a*((j-k : ℕ) : ℝ)*D/j) ≤
            p+1+(j : ℝ)/(Real.exp 1*a*((j-k : ℕ) : ℝ)) ∧
          p+1+(j : ℝ)/(Real.exp 1*a*((j-k : ℕ) : ℝ)) ≤ 3*pathWeight M p j a)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ d : List ℕ, 1 ≤ d.length → ∀ pivot : ℕ,
        pivot < d.length → ∀ z ∈ Ω,
        fullLinearCoefficient jointTheory z d pivot j = PowerSeries.coeff j
          (ComplexCanonical.mergerSeries kernelReferenceRoot z (completeComplexJet jointTheory z)
            d[pivot]! (d.eraseIdx pivot)+
           ComplexCanonical.nonseparatingSeries kernelReferenceRoot z (completeComplexJet
             jointTheory z)
            d[pivot]! (d.eraseIdx pivot))) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ a ∈ Ioc (0 : ℝ) (σ1-σ0),
        ∀ d : List ℕ, 1 ≤ d.length → ∀ v dir n, IsDegreePath v dir n d → ∀ z ∈ Ω,
        ENNReal.ofReal (fullLinearPathNorm jointTheory z v dir n j/
          (pathWeight M d.length j a^j*Real.exp ((σ0+a)*d.sum))) ≤
            ENNReal.ofReal (C*Real.exp (a/(M : ℝ)))*fullLinearBudget norms M j a) ∧
      (∀ j p g s r : ℕ, 1 ≤ p → r = 2*g+s → 2 ≤ r → r ≤ j →
        Stable g (s+1) → ∀ a ∈ Ioc (0 : ℝ) (σ1-σ0),
        complexity g (s+1) = r-1 ∧
        (dimension g (s+1) : ℝ) = (g : ℝ)+r-2 ∧
        (dimension g (s+1) : ℝ) ≤ 3*(r : ℝ)/2-2 ∧
        (∀ tail : List ℕ, tail.length = s →
          (boundedNodeDegrees g tail).card ≤ 2*r+1 ∧
          (∀ node : ℕ, dimension g (s+1) < node+tail.sum → ∀ z ∈ Ω,
            WP.Analysis.complexSmallW jointTheory kernelReferenceRoot g (node::tail) z = 0) ∧
          (∀ node : ℕ, ∀ z ∈ Ω,
            ‖WP.Analysis.complexSmallW jointTheory kernelReferenceRoot g (node::tail) z‖ ≤
              C^r*Real.Gamma ((r-1 : ℕ) : ℝ))) ∧
        C^r*(Nat.choose (p-1) s : ℝ)*(2*(r : ℝ)+1)*Real.Gamma ((r-1 : ℕ) : ℝ) ≤
          C1^r*((p+r : ℕ) : ℝ)^r ∧
        C1^r*((p+r : ℕ) : ℝ)^r ≤ C1^r*pathWeight M p j a^r ∧
        (∀ D : ℕ, (∑ m ∈ Finset.range D, Real.exp ((σ0+a)*m)) ≤
          C*Real.exp ((σ0+a)*D)) ∧
        (∀ q : ℕ, (((j*r : ℕ) : ℝ)^q/(q.factorial : ℝ)) ≤
          (a/(M : ℝ))^q*pathWeight M p j a^q*Real.exp (r : ℝ)) ∧
        (∀ factors : List (ℝ × ℕ), ∀ i k q : ℕ, r+i+k+q = j →
          shiftExponent factors ≤ r+i+k →
          (∀ ca ∈ factors, |ca.1| ≤ (r : ℝ)) →
          |PowerSeries.coeff q (rationalShiftProduct factors)| ≤
            (((j*r : ℕ) : ℝ)^q/(q.factorial : ℝ))) ∧
        (∀ v pchild : ℕ, pchild ≤ p+r → r+v ≤ j →
          pathWeight M pchild v a^v ≤ pathWeight M p j a^v)) :=
  exponential_degree_path_sum jointTheory σ0 σ1 hσ0 hσ01 hσρ

end WP.V5.Task2.HigherOrder.Remaining2
