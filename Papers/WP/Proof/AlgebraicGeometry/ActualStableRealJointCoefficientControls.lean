import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry
import Papers.WP.Proof.Statements.V5.HigherOrder.IntermediateStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.KernelWeightStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourCoefficientMajorantStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourRemainderMajorantStatements
import Papers.WP.Proof.Statements.FirstCorrection

/-! Endpoint, kernel and finite model estimates on the realized intersection theory. -/

open Set Filter MeasureTheory Asymptotics
open scoped _root_.Topology
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

namespace WP.V5.Task2.HigherOrder
open Set Filter Asymptotics
open WP WP.HigherOrder

theorem actual_amplitude_kernel_homogeneity :
    ∃ F : ℕ → List ℕ → PositiveConvolution.KernelPolynomial,
      F 0 [0,0,0] = MvPolynomial.X 0 ∧
      F 1 [1] = MvPolynomial.C (1/8)*MvPolynomial.X 0 ∧
      F 1 [0] = MvPolynomial.C (1/8)*MvPolynomial.X 1 ∧
      ∀ (g : ℕ) (d : List ℕ), Stable g d.length → 1 ≤ d.length →
        PositiveConvolution.BiHomogeneous (F g d) (complexity g d.length)
          (3*(g:ℤ)-3+(d.length:ℤ)-(d.sum:ℤ)) ∧
        (∀ Y ∈ Ico (0:ℝ) y₀,
          shifted jointTheory g d Y = PositiveConvolution.evalKernel
            (fun l => realCoeff (fun z => (K Y z)⁻¹) l) (F g d)) ∧
        (∀ (a : ℝ) (v : ℕ → ℝ),
          PositiveConvolution.evalKernel (fun l => a*v l) (F g d) =
            a^(complexity g d.length)*PositiveConvolution.evalKernel v (F g d)) :=
  WP.V5.Task2.HigherOrder.amplitude_kernel_homogeneity jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open Set Filter Asymptotics
open WP WP.HigherOrder

theorem actual_exact_endpoint_limit :
    ∀ (g p : ℕ) (_hg : 2 ≤ g) (_hp : 1 ≤ p),
    Tendsto (fun Y => Real.pi*markedF jointTheory g p (XR Y)/markedModel g p Y)
      (𝓝[<] y₀) (𝓝 (exactEndpoint jointTheory g p)) :=
  WP.V5.Task2.HigherOrder.exact_endpoint_limit jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open Set Filter Asymptotics
open WP WP.HigherOrder

theorem actual_endpoint_first_correction :
    jumpCoefficient 1 = -1/8 ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |Real.pi*pureC jointTheory g (List.replicate (3*g-3) 2)-(1-2/(9*(g:ℝ)))| ≤ C/(g:ℝ)^2) ∧
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧
      ∀ g : ℕ, G ≤ g →
        let h : ℝ := complexity g p
        let m := dimension g p
        |Real.pi*pureC jointTheory g (List.replicate p 0 ++ List.replicate m 2)-
          (1+((p:ℝ)*(5-(p:ℝ))/15-4/9)/h)| ≤ C/h^2 ∧
        |model g (List.replicate p 0) y₀/
          (Real.Gamma h/(4:ℝ)^g*Real.rpow (2/15:ℝ) (-h)/
            Real.sqrt (2*Real.pi*h*(15/4:ℝ)))-
          (1+(-(p:ℝ)^2/30+4*(p:ℝ)/15-19/180)/h)| ≤ C/h^2 ∧
        |exactEndpoint jointTheory g p-(1+firstEndpointConstant p/h)| ≤ C/h^2) :=
  WP.V5.Task2.HigherOrder.endpoint_first_correction jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open Set Filter Asymptotics
open WP WP.HigherOrder

theorem actual_endpoint_transport_vanishing :
    (∀ p j : ℕ, 1 ≤ p → 1 ≤ j → transportCoefficient jointTheory p j y₀ = 0) ∧
    (∃ (U V : Set ℂ) (γ q : ℕ → ℕ → ℂ → ℂ) (C : ℝ),
      IsOpen U ∧ IsOpen V ∧ V ⊆ U ∧ 0 < C ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ V) ∧
      ∀ p j : ℕ, 1 ≤ p → 1 ≤ j →
        AnalyticOnNhd ℂ (γ p j) U ∧ AnalyticOnNhd ℂ (q p j) V ∧
        (∀ Y ∈ Icc (0:ℝ) y₀, γ p j Y = (transportCoefficient jointTheory p j Y:ℂ)) ∧
        (∀ Y ∈ Ico (0:ℝ) y₀, q p j Y = (transportCoefficient jointTheory p j Y/(A Y*r Y):ℂ)) ∧
        BddAbove {‖γ p j z‖ | z ∈ U} ∧
        (∀ B : ℝ, 0 ≤ B → (∀ z ∈ U, ‖γ p j z‖ ≤ B) →
          ∀ z ∈ V, ‖q p j z‖ ≤ C*B)) :=
  WP.V5.Task2.HigherOrder.endpoint_transport_vanishing jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder.Remaining
open Set Filter
open WP WP.HigherOrder

theorem actual_kernel_moments_children_shifts_counts :
    ∃ (Ω : Set ℂ) (ρ C0 Amax : ℝ) (M : ℕ),
      PolynomialKernelControl jointTheory Ω ρ C0 Amax ∧ 1 ≤ C0 ∧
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
        (Nat.choose (p-1) s : ℝ)*‖WP.Analysis.complexSmallW jointTheory kernelReferenceRoot g d
          z‖ ≤
          C0^r*(p : ℝ)^s*Real.Gamma (r : ℝ)/(s.factorial : ℝ) ∧
        C0^r*(p : ℝ)^s*Real.Gamma (r : ℝ)/(s.factorial : ℝ) ≤ C0^r*((p+r : ℕ) : ℝ)^r ∧
        C0^r*((p+r : ℕ) : ℝ)^r ≤ C0^r*scalarOrderWeight (M : ℝ) j p^r) :=
  WP.V5.Task2.HigherOrder.Remaining.kernel_moments_children_shifts_counts jointTheory

end WP.V5.Task2.HigherOrder.Remaining

namespace WP.V5.Task2.HigherOrder.Remaining
open Set Filter
open WP WP.HigherOrder

theorem actual_polynomial_coefficient_four_majorants :
    ∃ (Ω : Set ℂ) (ρ C0 Amax b1 b3 C B0 : ℝ) (M : ℕ) (a star : FourSeries),
      PolynomialCoefficientCertificate jointTheory Ω ρ C0 Amax b1 b3 C B0 M a star :=
  WP.V5.Task2.HigherOrder.Remaining.polynomial_coefficient_four_majorants jointTheory

end WP.V5.Task2.HigherOrder.Remaining

namespace WP.V5.Task2.HigherOrder.Remaining
open Set Filter
open WP WP.HigherOrder

theorem actual_polynomial_remainder_four_majorants :
    ∃ (Ω : Set ℂ) (ρ C0 Amax b1 b3 C B0 : ℝ) (M : ℕ)
      (coeff star err : FourSeries) (Cex b δ0 A0 Crem Brem : ℝ),
      PolynomialCoefficientCertificate jointTheory Ω ρ C0 Amax b1 b3 C B0 M coeff star ∧
      0 < b ∧ 0 < δ0 ∧ δ0 ≤ 1 ∧ B0*δ0 < 1/2 ∧ 0 < A0 ∧
      0 < Crem ∧ 0 < Brem ∧ ExactFactorControl jointTheory M δ0 Cex ∧
      RepresentsRemainderSup jointTheory M err ∧
      (∀ row, PowerSeries.constantCoeff (err row) = 0) ∧
      let V := knownAndExactMajorant Cex C B0
      let Rstar := scalarErrorMajorant V b δ0 A0
      RemainderFourInequalities err V b δ0 ∧
      PowerSeries.constantCoeff (errorKernelE V b) = 0 ∧
      PowerSeries.constantCoeff (errorKernelH V b) = 0 ∧
      PowerSeries.constantCoeff (errorKernelG V b) = 0 ∧
      seriesLE (totalErrorSeries err)
        (PowerSeries.C A0*errorForcing V b δ0+
          PowerSeries.C A0*(errorKernelE V b+errorKernelH V b+errorKernelG V b)*totalErrorSeries
            err) ∧
      SeriesAnalyticNearZero Rstar ∧
      (∀ L, 0 ≤ PowerSeries.coeff L Rstar ∧
        PowerSeries.coeff L (totalErrorSeries err) ≤ PowerSeries.coeff L Rstar ∧
        PowerSeries.coeff L Rstar ≤ Crem*Brem^L) :=
  WP.V5.Task2.HigherOrder.Remaining.polynomial_remainder_four_majorants jointTheory

end WP.V5.Task2.HigherOrder.Remaining

namespace WP.V5.Task2.HigherOrder
open Set Filter Asymptotics
open WP WP.HigherOrder

theorem actual_second_order_prefactors :
    (∀ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |W jointTheory (g-1) (p+2) Y/W jointTheory g p Y-(1-alpha p Y/(complexity g p:ℝ))| ≤
        C/(complexity g p:ℝ)^2) ∧
    (∀ p : ℕ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |W jointTheory g (p-1) Y/W jointTheory g p Y-
        A Y/(complexity g p:ℝ)*(1+(1-transportBeta (p-1) Y)/(complexity g p:ℝ))| ≤
        C/(complexity g p:ℝ)^3) ∧
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |2*W jointTheory (g-1) (p+1) Y/W jointTheory g p Y-
        2*A Y/(complexity g p:ℝ)*
          (1+(1-transportBeta (p+1) Y-alpha p Y)/(complexity g p:ℝ))| ≤
        C/(complexity g p:ℝ)^3) :=
  WP.V5.Task2.HigherOrder.second_order_prefactors jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open Set Filter Asymptotics
open WP WP.HigherOrder

theorem actual_second_transport :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    (∀ Y ∈ Icc (0:ℝ) y₀,
      transportGamma p Y = transportBeta p Y^2-transportBeta p Y-
        (∑' d : ℕ, bCoeff Y (d+1)*secondProfile Y ((d+1)::List.replicate p 0))/A Y) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Ico (0:ℝ) y₀,
        |A Y*r Y*deriv (fun v : ℝ => Real.log (markedF jointTheory g p (XR v))) Y-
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
      A y₀*W jointTheory g (p+1) y₀/((complexity g p:ℝ)*W jointTheory g p y₀) =
        1-(p:ℝ)/(5*(complexity g p:ℝ))) :=
  WP.V5.Task2.HigherOrder.second_transport jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open Set Filter Asymptotics
open WP WP.HigherOrder

theorem actual_small_index_finite_model_expansion :
    ∀ (p : ℕ) (_hp : 1 ≤ p)
    (K : ℕ) (_hK : 1 ≤ K),
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ g : ℕ, H ≤ (complexity g p:ℝ) →
      let h : ℝ := complexity g p
      let s₁ : ℝ := 2
      let s₂ : ℝ := iteratedDeriv 2 extractionS 0/2
      let d₁ : ℝ := deriv (extractionB p) 0
      ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
        (∀ᶠ u : ℝ in 𝓝 0, F u = (finiteMarkedRealModel jointTheory g p K u:ℂ)) ∧
        ∀ k : ℕ, (k:ℝ) ≤ Real.rpow h (1/4:ℝ) →
          |(k.factorial:ℝ)*realCoeff F k/((markedModel g p 0/Real.pi)*(s₁*h)^k)-
            (1+((s₂/s₁^2)*(k:ℝ)*((k:ℝ)-1)+(d₁/s₁)*(k:ℝ)+
              markedCoefficient jointTheory p 1 0)/h)| ≤ C*((k:ℝ)+1)^4/h^2 ∧
          |(k.factorial:ℝ)*extractionQ g p k/((markedModel g p 0/Real.pi)*(s₁*h)^k)-
            (1+((s₂/s₁^2)*(k:ℝ)*((k:ℝ)-1)+(d₁/s₁)*(k:ℝ))/h)| ≤
              C*((k:ℝ)+1)^4/h^2 :=
  WP.V5.Task2.HigherOrder.small_index_finite_model_expansion jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open Set Filter Asymptotics
open WP WP.HigherOrder

theorem actual_leading_model_central_decay :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ c C M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < M₀ ∧
    ∀ g k : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let h : ℝ := complexity g p
      let M := min h (k:ℝ)
      (k:ℝ) = h*Psi x → M₀ ≤ M →
      ∃ J : ℂ → ℂ, IsLocalFiniteMarkedModel jointTheory g p k 0 x (2*c*Real.sqrt M) J ∧
        ∀ t : ℝ, |t| ≤ c*Real.sqrt M →
          ‖J ((t:ℂ)*Complex.I)‖ ≤ C*Real.exp (-t^2/4) :=
  WP.V5.Task2.HigherOrder.leading_model_central_decay jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder
open Set Filter Asymptotics
open WP WP.HigherOrder

theorem actual_retained_mass_sizes :
    (∀ a b : ℝ, 0 < a → a ≤ b → b < xCritical →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ Icc a b,
        c ≤ 1/(universalV jointTheory x).re ∧ 1/(universalV jointTheory x).re ≤ C ∧
        c ≤ x/(universalV jointTheory x).re ∧ x/(universalV jointTheory x).re ≤ C) ∧
    (∃ ε c C : ℝ, 0 < ε ∧ ε < xCritical ∧ 0 < c ∧ 0 < C ∧
      ∀ x ∈ Ioo (0:ℝ) ε, c ≤ 1/(universalV jointTheory x).re ∧
        1/(universalV jointTheory x).re ≤ C ∧ c*x ≤ x/(universalV jointTheory x).re ∧
        x/(universalV jointTheory x).re ≤ C*x) :=
  WP.V5.Task2.HigherOrder.retained_mass_sizes jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.HigherOrder
open WP.HigherOrder

theorem actual_first_correction :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ Y ∈ Set.Ico 0 y₀,
      |Real.pi*markedF jointTheory g p (XR Y)/markedModel g p Y -
        (1+firstMarkedCorrection p Y/(complexity g p : ℝ))| ≤
      C*Real.log (g+1)/(g : ℝ)^2 :=
  WP.HigherOrder.first_correction jointTheory

end WP.HigherOrder
