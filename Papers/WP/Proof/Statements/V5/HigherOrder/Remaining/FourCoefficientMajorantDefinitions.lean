import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.GevreyOneStatements
import Papers.WP.Proof.HigherOrder.OrderWeights

/-! The literal four-series polynomial coefficient majorant of Appendix C.
The raw suprema live in ENNReal. No conversion of an infinite supremum to a
real number is used; finiteness and real representatives are conclusions. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators ENNReal
namespace WP.V5.Task2.HigherOrder.Remaining
open WP WP.HigherOrder
abbrev RSeries := PowerSeries ℝ

/-- The four rows of the source system; genus means p >= 2 and descent means p = 1. -/
inductive FourRow where
  | profile | cusp | genus | descent
  deriving DecidableEq

abbrev FourSeries := FourRow → RSeries

/-- Exact polynomially normalized complex coefficient supremum, including every marking and degree. -/
def rawCoefficientSup (P : PsiTheory) (Ω : Set ℂ) (M j : ℕ) : FourRow → ℝ≥0∞
  | .profile => ⨆ d : List ℕ, ⨆ (_ : 1 ≤ d.length), ⨆ z ∈ Ω,
      ENNReal.ofReal (‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j‖ /
        profileOrderWeight (M : ℝ) j d^(2*j))
  | .cusp => ⨆ p : ℕ, ⨆ (_ : 1 ≤ p), ⨆ z ∈ Ω,
      ENNReal.ofReal (‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j‖ /
        scalarOrderWeight (M : ℝ) j p^(2*j))
  | .genus => ⨆ p : ℕ, ⨆ (_ : 2 ≤ p), ⨆ z ∈ Ω,
      ENNReal.ofReal (‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j‖ /
        scalarOrderWeight (M : ℝ) j p^(2*j))
  | .descent => ⨆ z ∈ Ω,
      ENNReal.ofReal (‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z 1 j‖ /
        scalarOrderWeight (M : ℝ) j 1^(2*j))

/-- The actual lower kernel norm used in the source normalization of b2. -/
def kernelNormInf (Ω : Set ℂ) : ℝ :=
  sInf ((fun z => ‖ComplexCanonical.kernelA kernelReferenceRoot z‖) '' Ω)

/-- The source geometric moment constant, with the exact (n+1) shift. -/
def polynomialMomentConstant (ρ C0 : ℝ) (M : ℕ) : ℝ :=
  C0 * ∑' n : ℕ, ρ⁻¹^n * Real.exp (2*((n : ℝ)+1)/(M : ℝ))

/-- Ordinary kernel and bounded-component input clauses on the same domain. -/
def PolynomialKernelControl (P : PsiTheory) (Ω : Set ℂ) (ρ C0 Amax : ℝ) : Prop :=
  IsOpen Ω ∧ Convex ℝ Ω ∧ Ω ⊆ kernelReferenceDomain ∧
  (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω) ∧
  1 < ρ ∧ 0 < C0 ∧ 0 < kernelNormInf Ω ∧ 0 < Amax ∧
  (∀ z ∈ Ω, ‖ComplexCanonical.kernelA kernelReferenceRoot z‖ ≤ Amax) ∧
  (∀ z ∈ Ω, ∀ l : ℕ,
    ‖WP.Analysis.complexWeightCoeff kernelReferenceRoot l z‖ ≤ C0/ρ^l) ∧
  (∀ z ∈ Ω, ∀ d : ℕ, 1 ≤ d →
    ‖WP.Analysis.complexDilatonCoefficient kernelReferenceRoot d z‖ ≤ C0/ρ^d) ∧
  (∀ g : ℕ, ∀ d : List ℕ, Stable g d.length → ∀ z ∈ Ω,
    ‖WP.Analysis.complexSmallW P kernelReferenceRoot g d z‖ ≤
      C0^(complexity g d.length)*Real.Gamma (complexity g d.length : ℝ))

/-- Weighted kernel sums on any source weight S >= Mj, S >= 1. -/
def PolynomialMomentControl (Ω : Set ℂ) (M : ℕ) (C1 : ℝ) : Prop :=
  ∀ z ∈ Ω, ∀ j k : ℕ, k ≤ 2*j → ∀ S : ℝ, 1 ≤ S → (M : ℝ)*j ≤ S →
    Summable (fun l : ℕ => ‖WP.Analysis.complexWeightCoeff kernelReferenceRoot l z‖ *
      (S+(l : ℝ)+1)^k) ∧
    Summable (fun d : ℕ => ‖WP.Analysis.complexDilatonCoefficient kernelReferenceRoot (d+1) z‖ *
      (S+((d+1 : ℕ) : ℝ)+1)^k) ∧
    (∑' l : ℕ, ‖WP.Analysis.complexWeightCoeff kernelReferenceRoot l z‖ *
      (S+(l : ℝ)+1)^k) ≤ C1*S^k ∧
    (∑' d : ℕ, ‖WP.Analysis.complexDilatonCoefficient kernelReferenceRoot (d+1) z‖ *
      (S+((d+1 : ℕ) : ℝ)+1)^k) ≤ C1*S^k

/-- Nonnegative real representatives of the actual finite ENNReal suprema. -/
def RepresentsCoefficientSup (P : PsiTheory) (Ω : Set ℂ) (M : ℕ) (a : FourSeries) : Prop :=
  ∀ row j, rawCoefficientSup P Ω M j row ≠ ⊤ ∧
    0 ≤ PowerSeries.coeff j (a row) ∧
    ENNReal.ofReal (PowerSeries.coeff j (a row)) = rawCoefficientSup P Ω M j row

def barGenus (a : FourSeries) : RSeries :=
  PowerSeries.mk (fun j => max (PowerSeries.coeff j (a .genus))
    (PowerSeries.coeff j (a .descent)))

def formalExp (b : ℝ) : RSeries := finiteExp (PowerSeries.C b*PowerSeries.X)

def coefficientLoss (b : ℝ) (C G : RSeries) : RSeries :=
  PowerSeries.C b*PowerSeries.X*C^2*G^2

/-- The four separate source inequalities FE-maj-E/C/H/G, with b2 and b4 fixed externally. -/
def CoefficientFourInequalities (a : FourSeries) (b1 b2 b3 b4 : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    PowerSeries.coeff j (a .profile) ≤ PowerSeries.coeff j
      (PowerSeries.C b1*formalExp 1*a .profile*
        (PowerSeries.X*a .cusp*barGenus a +
          (coefficientLoss b1 (a .cusp) (barGenus a))^2 *
            (1-coefficientLoss b1 (a .cusp) (barGenus a))⁻¹)) ∧
    PowerSeries.coeff j (a .cusp) ≤ PowerSeries.coeff j
      (PowerSeries.C b2*formalExp 1*a .profile) ∧
    PowerSeries.coeff j (a .genus) ≤ PowerSeries.coeff j
      (PowerSeries.C b3*a .profile + PowerSeries.C b3*formalExp 1*
        coefficientLoss b3 (a .cusp) (barGenus a)*
          (1-coefficientLoss b3 (a .cusp) (barGenus a))⁻¹) ∧
    PowerSeries.coeff j (a .descent) ≤ PowerSeries.coeff j
      (PowerSeries.C b4*formalExp 1*a .genus*a .cusp*(2-a .cusp)⁻¹)

/-- Exact maximum b = max(1,b1,b2,b3,b4). -/
def fourMajorantBase (b1 b2 b3 b4 : ℝ) : ℝ := max 1 (max b1 (max b2 (max b3 b4)))

/-- The literal four unknowns of FE-system, with unit constant coefficients. -/
def CoefficientFourSystem (b : ℝ) (a : FourSeries) : Prop :=
  (∀ row, PowerSeries.constantCoeff (a row) = 1) ∧
  a .profile = 1+PowerSeries.C b*formalExp 1*a .profile*
    (PowerSeries.X*a .cusp*a .descent +
      (coefficientLoss b (a .cusp) (a .descent))^2*
        (1-coefficientLoss b (a .cusp) (a .descent))⁻¹) ∧
  a .cusp = 1+PowerSeries.C b*(formalExp 1*a .profile-1) ∧
  a .genus = 1+PowerSeries.C b*(a .profile-1)+PowerSeries.C b*formalExp 1*
    coefficientLoss b (a .cusp) (a .descent)*
      (1-coefficientLoss b (a .cusp) (a .descent))⁻¹ ∧
  a .descent = 1+PowerSeries.C b*(formalExp 1*a .genus*a .cusp*(2-a .cusp)⁻¹-1)

def seriesValue (f : RSeries) (t : ℝ) : ℝ := ∑' j : ℕ, PowerSeries.coeff j f*t^j

/-- Genuine local convergence of all four auxiliary series; no inverse-genus series is evaluated. -/
def FourSeriesAnalyticNearZero (a : FourSeries) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ row,
    AnalyticOnNhd ℝ (seriesValue (a row)) (Metric.ball 0 r) ∧
    ∀ t : ℝ, |t| < r → Summable (fun j : ℕ => PowerSeries.coeff j (a row)*t^j)

/-- Complete coefficient-majorant conclusions on one fixed domain and weight choice.
This transparent proposition is never an assumed field of kernel data. -/
def PolynomialCoefficientCertificate (P : PsiTheory) (Ω : Set ℂ)
    (ρ C0 Amax b1 b3 C B0 : ℝ) (M : ℕ) (a star : FourSeries) : Prop :=
PolynomialKernelControl P Ω ρ C0 Amax ∧
      2 ≤ M ∧ Real.exp (2/(M : ℝ)) < ρ ∧
      Summable (fun n : ℕ => ρ⁻¹^n*Real.exp (2*((n : ℝ)+1)/(M : ℝ))) ∧
      let C1 := polynomialMomentConstant ρ C0 M
      let b2 := C1/kernelNormInf Ω
      let b4 := Real.exp (12/(M : ℝ))
      let b := fourMajorantBase b1 b2 b3 b4
      0 < C1 ∧ PolynomialMomentControl Ω M C1 ∧
      0 < b1 ∧ 0 < b3 ∧ 0 < C ∧ 0 < B0 ∧
      RepresentsCoefficientSup P Ω M a ∧
      (∀ row, PowerSeries.constantCoeff (a row) = 1) ∧
      CoefficientFourInequalities a b1 b2 b3 b4 ∧
      CoefficientFourSystem b star ∧
      (∀ other : FourSeries, CoefficientFourSystem b other → other = star) ∧
      FourSeriesAnalyticNearZero star ∧
      (∀ row j, 0 ≤ PowerSeries.coeff j (star row) ∧
        PowerSeries.coeff j (a row) ≤ PowerSeries.coeff j (star row) ∧
        PowerSeries.coeff j (star row) ≤ C*B0^j) ∧
      (∀ j, PowerSeries.coeff j (star .genus) ≤ PowerSeries.coeff j (star .descent)) ∧
      (∀ j d, 1 ≤ d.length → AnalyticOnNhd ℂ
        (fun z => ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j) Ω) ∧
      (∀ j p, 1 ≤ p → AnalyticOnNhd ℂ
        (fun z => ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j) Ω ∧
        AnalyticOnNhd ℂ
        (fun z => ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j) Ω)

end WP.V5.Task2.HigherOrder.Remaining
