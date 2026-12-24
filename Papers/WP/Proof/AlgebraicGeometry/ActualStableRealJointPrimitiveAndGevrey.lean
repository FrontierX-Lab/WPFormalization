import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry
import Papers.WP.Proof.Intersection.PrimitiveLower
import Papers.WP.Proof.Intersection.PrimitiveSeparating
import Papers.WP.Proof.Intersection.PrimitiveUpper
import Papers.WP.Proof.Intersection.PrimitiveNormalized
import Papers.WP.Proof.HigherOrder.SecondCoefficientCoherence
import Papers.WP.Proof.Statements.V5.HigherOrder.GevreyOneStatements
import Papers.WP.Proof.HigherOrder.V5MarkedCoefficientExtension
import Papers.WP.Proof.Statements.CoefficientBounds
import Papers.WP.Proof.Statements.GrowingMarkingFirstOrder
import Papers.WP.Proof.Statements.SecondProfile
import Papers.WP.Proof.Statements.TopologyTails
import Papers.WP.Proof.HigherOrder.V5CanonicalCoefficientBounds
import Papers.WP.Proof.Marked.AllMarkingGammaEnvelope
import Papers.WP.Proof.Marked.LinearMarkingTailTheorem

/-! Primitive estimates and marked expansions for the realized intersection theory. -/

open Set Filter
open scoped Topology
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

namespace WP

theorem actual_signedPrimitive_lower_aux :
    ∀ (h : ℕ),
    ∀ g : ℕ, ∀ d : List ℤ, 1 ≤ g → Stable g d.length →
      (∀ k ∈ d, 0 ≤ k) → d.count 0 ≤ 2 →
      d.sum = 3*(g : ℤ)-3+d.length → complexity g d.length = h →
      (1/6 : ℝ) ≤ signedPureC jointTheory g d :=
  WP.signedPrimitive_lower_aux jointTheory

end WP

namespace WP

theorem actual_pureC_primitive_lower :
    ∀ (g : ℕ) (d : List ℕ)
    (_hg : 1 ≤ g) (_hn : 1 ≤ d.length) (_hd : ∀ k ∈ d, 0 < k)
    (_hdim : d.sum = dimension g d.length), (1/6 : ℝ) ≤ pureC jointTheory g d :=
  WP.pureC_primitive_lower jointTheory

end WP

namespace WP

theorem actual_primitiveSeparating_bound :
    ∀ (g pivot : ℕ) (d : List ℤ)
    (_hg : 2 ≤ g) (_hd : ∀ k ∈ (pivot : ℤ) :: d, 2 ≤ k)
    (_hdim : ((pivot : ℤ) :: d).sum = 3*(g : ℤ)-3+(d.length+1))
    (_hupp : ∀ g' c, 1 ≤ g' → Stable g' c.length → (∀ k ∈ c, 0 ≤ k) →
      c.count 0 ≤ 1 → c.sum = 3*(g' : ℤ)-3+c.length →
      complexity g' c.length < complexity g (d.length+1) → signedPureC jointTheory g' c ≤ 1),
    (∑ u ∈ Finset.range (pivot-1), ∑ g₁ ∈ Finset.range (g+1),
      ∑ I ∈ (Finset.range d.length).powerset,
        primitiveSeparatingTerm jointTheory g pivot d u g₁ I) ≤
      2/(((complexity g (d.length+1) : ℝ)-1)*((complexity g (d.length+1) : ℝ)-2)) :=
  WP.primitiveSeparating_bound jointTheory

end WP

namespace WP

theorem actual_signedPrimitive_upper_aux :
    ∀ (h : ℕ),
    ∀ g : ℕ, ∀ d : List ℤ, 1 ≤ g → Stable g d.length → (∀ k ∈ d, 0 < k) →
      d.sum = 3*(g : ℤ)-3+d.length → complexity g d.length = h →
      signedPureC jointTheory g d ≤ primitiveMajorant (complexity g d.length) :=
  WP.signedPrimitive_upper_aux jointTheory

end WP

namespace WP

theorem actual_pureC_primitive_upper :
    ∀ (g : ℕ) (d : List ℕ)
    (_hg : 1 ≤ g) (_hn : 1 ≤ d.length) (_hd : ∀ k ∈ d, 0 < k)
    (_hdim : d.sum = dimension g d.length), pureC jointTheory g d ≤ 1 :=
  WP.pureC_primitive_upper jointTheory

end WP

namespace WP

theorem actual_signedPureC_dvv :
    ∀ (g pivot : ℕ) (d : List ℤ)
    (_hd : ∀ k ∈ d, 0 ≤ k) (_hh : 2 ≤ complexity g (d.length+1)),
    signedPureC jointTheory g ((pivot : ℤ) :: d) = primitiveDvvRHS jointTheory g pivot d :=
  WP.signedPureC_dvv jointTheory

end WP

namespace WP.HigherOrder

theorem actual_markedCoefficient_one_eq_firstMarkedCorrection :
    ∀ (p : ℕ)
    (Y : ℝ) (_hY : Y ∈ Set.Icc (0:ℝ) y₀),
      markedCoefficient jointTheory p 1 Y=firstMarkedCorrection p Y :=
  WP.HigherOrder.markedCoefficient_one_eq_firstMarkedCorrection jointTheory

end WP.HigherOrder

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_marked_coefficients_gevrey_one :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      GevreyOneExtensionPair (logarithmicMarkedCoefficient jointTheory p)
        (markedCoefficient jointTheory p) C B :=
  WP.V5.Task2.HigherOrder.marked_coefficients_gevrey_one jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.HigherOrder.V5
open PowerSeries

theorem actual_markedCoefficient_common_complex_gevrey_one :
    ∀ (p:ℕ) (_hp :1 ≤ p),
    ∃C B:ℝ,0<C ∧ 0<B ∧
      ∃ (Ω:Set ℂ) (aC LC:ℕ→ℂ→ℂ), IsOpen Ω ∧
      (∀Y ∈ Icc (0:ℝ) y₀,(Y:ℂ) ∈ Ω) ∧
      (∀j,AnalyticOnNhd ℂ (aC j) Ω ∧ AnalyticOnNhd ℂ (LC j) Ω) ∧
      (∀j Y,Y ∈ Icc (0:ℝ) y₀→aC j (Y:ℂ)=(logarithmicMarkedCoefficient jointTheory p j Y:ℂ) ∧
        LC j (Y:ℂ)=(markedCoefficient jointTheory p j Y:ℂ)) ∧
      ∀j z,z ∈ Ω→‖aC j z‖+‖LC j z‖ ≤ C*B^j*(j.factorial:ℝ) :=
  WP.HigherOrder.V5.markedCoefficient_common_complex_gevrey_one jointTheory

end WP.HigherOrder.V5

namespace WP

theorem actual_coefficient_bounds :
    HigherOrder.ComplexCanonical.CanonicalCoefficientBoundsTarget jointTheory :=
  WP.coefficient_bounds jointTheory

end WP

namespace WP

theorem actual_growing_marking_first_order :
    ∀ (M₀ : ℝ) (_hM : 0 < M₀),
    ∃ C : ℝ, 0 < C ∧ ∃ h₀ : ℕ, ∀ g p : ℕ, 1 ≤ p →
    h₀ ≤ complexity g p → (p : ℝ) ≤ M₀*Real.sqrt (complexity g p) →
    ∀ Y ∈ Set.Icc 0 y₀,
      (∀ d : List ℕ, d.length = p →
        0 ≤ 1-profile jointTheory g d Y ∧ 1-profile jointTheory g d Y ≤
          min 1 (C*(d.sum : ℝ)*(d.sum+p+1)/complexity g p)) ∧
      |cuspCorrection jointTheory g p Y-1|+
          |genusCorrection jointTheory g p Y-1| ≤ C*(p+1)/complexity g p :=
  WP.growing_marking_first_order jointTheory

end WP

namespace WP

theorem actual_second_profile :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ d : List ℕ, d.length = p →
      (d.sum : ℝ) ≤ Real.rpow (complexity g p : ℝ) (1/8 : ℝ) →
      ∀ Y ∈ Set.Icc 0 y₀,
        |profile jointTheory g d Y - (1-degreeCorrection d Y/(complexity g p : ℝ)+
          HigherOrder.secondProfile Y d/(complexity g p : ℝ)^2)| ≤
          C*((d.sum : ℝ)+1)^6/(complexity g p : ℝ)^3 :=
  WP.second_profile jointTheory

end WP

namespace WP.HigherOrder

theorem actual_second_profile_path_independent :
    ∀ (p : ℕ) (_hp : 1 ≤ p)
    (Y : ℝ) (_hY : Y ∈ Set.Icc 0 y₀) (v w : ℕ → List ℕ) (i j : ℕ → ℕ) (n m : ℕ)
    (_hvlen : ∀ s < n, (v s).length = p) (_hwlen : ∀ s < m, (w s).length = p)
    (_hi : ∀ s < n, i s < (v s).length) (_hj : ∀ s < m, j s < (w s).length)
    (_hv : ∀ s < n, v (s+1) = raiseDegree (v s) (i s))
    (_hw : ∀ s < m, w (s+1) = raiseDegree (w s) (j s))
    (_hstart : v 0 = w 0) (_hend : v n = w m),
    (∑ s ∈ Finset.range n, secondIncrement Y (i s) (v s)) =
      ∑ s ∈ Finset.range m, secondIncrement Y (j s) (w s) :=
  WP.HigherOrder.second_profile_path_independent jointTheory

end WP.HigherOrder

namespace WP

theorem actual_topology_tails :
    ∀ (M₀ : ℝ) (_hM₀ : 0 < M₀),
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∃ H : ℕ,
      (∀ g p : ℕ, 1 ≤ p → H ≤ complexity g p →
        (p : ℝ) ≤ M₀*Real.sqrt (complexity g p : ℝ) →
        ∀ L : ℕ, 2 ≤ L → (L : ℝ) ≤ Real.sqrt (complexity g p : ℝ) →
        ∀ Y ∈ Set.Icc 0 y₀,
          separatingSTail jointTheory g p L Y ≤ C*(B*((p : ℝ)+L)/(complexity g p : ℝ))^L) ∧
      (∀ g p : ℕ, 2 ≤ p → H ≤ complexity g p →
        (p : ℝ) ≤ M₀*Real.sqrt (complexity g p : ℝ) →
        ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ Real.sqrt (complexity g p : ℝ) →
        ∀ Y ∈ Set.Icc 0 y₀,
          separatingTTail jointTheory g p L Y ≤ C*(B*((p : ℝ)+L)/(complexity g p : ℝ))^L) :=
  WP.topology_tails jointTheory

end WP

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_recursive_gevrey_one_coefficients :
    ∀ (σ : ℝ)
    (_hσ : 0 < σ) (_hσρ : σ < Real.log kernelReferenceRadius),
    ∃ (Ω : Set ℂ) (C B : ℝ) (M : ℕ), 0 < C ∧ 0 < B ∧ 2 ≤ M ∧
      RecursiveGevreyOneCoefficients jointTheory σ Ω C B M :=
  WP.V5.Task2.HigherOrder.recursive_gevrey_one_coefficients jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.HigherOrder.V5
open PowerSeries

theorem actual_common_complex_gevrey_one_coefficients :
    ∃ (Ω : Set ℂ) (R : ℂ → ℂ) (ρ : ℝ), IsOpen Ω ∧ Convex ℝ Ω ∧
      (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω) ∧ 1 < ρ ∧ AnalyticOnNhd ℂ R Ω ∧
      (∀ (Y : ℝ), Y ∈ Icc (0 : ℝ) y₀ → ∀ j : ℕ,
        (∀ d, ComplexCanonical.profileCoefficient jointTheory R (Y : ℂ) d j =
            (WP.HigherOrder.profileCoefficient jointTheory Y d j : ℂ)) ∧
        (∀ p, ComplexCanonical.cuspCoefficient jointTheory R (Y : ℂ) p j =
            (WP.HigherOrder.cuspCoefficient jointTheory Y p j : ℂ)) ∧
        (∀ p, ComplexCanonical.genusCoefficient jointTheory R (Y : ℂ) p j =
            (WP.HigherOrder.genusCoefficient jointTheory Y p j : ℂ))) ∧
      (∀ j : ℕ,
        (∀ d, AnalyticOnNhd ℂ (fun z =>
            ComplexCanonical.profileCoefficient jointTheory R z d j) Ω) ∧
        (∀ p, AnalyticOnNhd ℂ (fun z => ComplexCanonical.cuspCoefficient jointTheory R z p j) Ω) ∧
        (∀ p, AnalyticOnNhd ℂ (fun z => ComplexCanonical.genusCoefficient jointTheory R z p j) Ω)) ∧
      (∀ σ : ℝ, 0 < σ → σ < Real.log ρ → ∃ C B M : ℝ, 0 < C ∧ 0 < B ∧ 0 < M ∧
        (∀ j : ℕ, ∀ d : List ℕ, ∀ z ∈ Ω,
          ‖ComplexCanonical.profileCoefficient jointTheory R z d j‖ ≤
            C * B ^ j * (d.length + M * j) ^ j * Real.exp (σ * d.sum)) ∧
        (∀ j p : ℕ, 1 ≤ p → ∀ z ∈ Ω,
          ‖ComplexCanonical.cuspCoefficient jointTheory R z p j‖ +
            ‖ComplexCanonical.genusCoefficient jointTheory R z p j‖ ≤
              C * B ^ j * (p + M * j) ^ j)) :=
  WP.HigherOrder.V5.common_complex_gevrey_one_coefficients jointTheory

end WP.HigherOrder.V5

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_recursive_gevrey_one_remainders :
    ∀ (σ : ℝ)
    (_hσ : 0 < σ) (_hσρ : σ < Real.log kernelReferenceRadius),
    ∃ (C B : ℝ) (M : ℕ), 0 < C ∧ 0 < B ∧ 2 ≤ M ∧
      RecursiveGevreyOneRemainders jointTheory σ C B M :=
  WP.V5.Task2.HigherOrder.recursive_gevrey_one_remainders jointTheory

end WP.V5.Task2.HigherOrder

namespace WP

theorem actual_W_all_marking_gamma_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ g p : ℕ, 1 ≤ p → Stable g p →
      ∀ Y ∈ Icc (0 : ℝ) y₀,
      W jointTheory g p Y ≤ C * Real.Gamma (complexity g p : ℝ) *
        (A Y)⁻¹ ^ complexity g p / Real.sqrt (complexity g p : ℝ) :=
  WP.W_all_marking_gamma_envelope jointTheory

end WP

namespace WP

theorem actual_linear_marking_and_order_ranges :
    ∃ η c C B : ℝ, 0 < η ∧ η < 1 ∧ 0 < c ∧ c < 1 ∧ 0 < C ∧ 0 < B ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p → ∀ Y ∈ Icc (0 : ℝ) y₀,
        W jointTheory g p Y ≤ C * Real.Gamma (complexity g p : ℝ) *
          (A Y)⁻¹ ^ complexity g p / Real.sqrt (complexity g p : ℝ)) ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p →
        (p : ℝ) ≤ η * (complexity g p : ℝ) →
        ∀ L : ℕ, 2 ≤ L → (L : ℝ) ≤ c * (complexity g p : ℝ) →
        ∀ Y ∈ Icc (0 : ℝ) y₀, separatingSTail jointTheory g p L Y ≤
          C * (B * ((p : ℝ) + L) / (complexity g p : ℝ)) ^ L) ∧
      (∀ g p : ℕ, 2 ≤ p → Stable g p →
        (p : ℝ) ≤ η * (complexity g p : ℝ) →
        ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ c * (complexity g p : ℝ) →
        ∀ Y ∈ Icc (0 : ℝ) y₀, separatingTTail jointTheory g p L Y ≤
          C * (B * ((p : ℝ) + L) / (complexity g p : ℝ)) ^ L) ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p →
        (p : ℝ) ≤ η * (complexity g p : ℝ) → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |cuspCorrection jointTheory g p Y - 1| + |genusCorrection jointTheory g p Y - 1| ≤
          C * ((p : ℝ) + 1) / (complexity g p : ℝ) ∧
        ∀ d : List ℕ, d.length = p → 0 ≤ 1 - profile jointTheory g d Y ∧
          1 - profile jointTheory g d Y ≤ min 1
            (C * (d.sum : ℝ) * ((d.sum : ℝ) + p + 1) / (complexity g p : ℝ))) :=
  WP.linear_marking_and_order_ranges jointTheory

end WP

namespace WP.V5.Task2.HigherOrder
open WP.HigherOrder

theorem actual_recursive_gevrey_one :
    ∀ (σ : ℝ)
    (_hσ : 0 < σ) (_hσρ : σ < Real.log kernelReferenceRadius),
    ∃ (Ω : Set ℂ) (C B : ℝ) (M : ℕ), 0 < C ∧ 0 < B ∧ 2 ≤ M ∧
      RecursiveGevreyOneCoefficients jointTheory σ Ω C B M ∧
      RecursiveGevreyOneRemainders jointTheory σ C B M :=
  WP.V5.Task2.HigherOrder.recursive_gevrey_one jointTheory

end WP.V5.Task2.HigherOrder
