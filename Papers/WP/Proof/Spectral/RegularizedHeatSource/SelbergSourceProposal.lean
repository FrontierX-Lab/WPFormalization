import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalExtension
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneDensity
import Papers.WP.Proof.Spectral.Cusps.CuspSplit
import Mathlib.Analysis.Meromorphic.NormalForm

/-! TYPE-ONLY proposal for independent Root review. There is no inhabitant,
new theorem, axiom or admission. The continuation is tied to the literal
actual Eisenstein series; the scattering matrix is computed, never supplied
as an arbitrary decoder. No WP/asymptotic/regularized-limit result is a field. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.RegularizedHeat.SourceProposal
open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.OrbitalGaussian WP.Task2.CoefficientsWindows

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Cusps.CuspAtlas Γ)

/-- Literal LEFT peripheral cosets H\Γ, with H=<the given actual primitive
period-one cusp generator>. Quotient.out is only a coset representative;
normal independence follows from the prescribed parabolic conjugacy. -/
abbrev CuspCosets (j : Fin C.count) :=
  Quotient (MulAction.orbitRel (Subgroup.zpowers (C.generator j)) Γ)

def initialEisensteinTerm (j : Fin C.count) (s : ℂ) (z : ℍ)
    (q : CuspCosets Γ C j) : ℂ :=
  let gamma : Γ:=q.out
  let y : ℝ:=((C.scaling j)⁻¹ • ((gamma : SL(2, ℝ)) • z)).im
  (y : ℂ)^s

/-- Normal analytic continuation specification, not a new statistical result.
Scalar normal form fixes removable values and uses zero at genuine scalar
poles; it excludes arbitrary isolated-value changes allowed by MeromorphicOn.
Its initial-half-plane equality is to the actual positive-height series. -/
def EisensteinIdentification (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ) : Prop :=
  (∀j s,1<s.re → ∀z : ℍ,Summable (initialEisensteinTerm Γ C j s z) ∧
    E j s (OrbitSurface.projection Γ z)=∑'q,initialEisensteinTerm Γ C j s z q) ∧
  (∀j x,MeromorphicNFOn (fun s=>E j s x) univ) ∧
  (∀j x s,s.re=1/2 → AnalyticAt ℂ (fun w=>E j w x) s) ∧
  (∀i j s,s.re=1/2 → Integrable
    (fun x : ℝ=>E j s (Cusps.horocyclePoint Γ (C.scaling i) x ⟨1,by norm_num⟩))
    (volume.restrict (Icc (0 : ℝ) 1)))

/-- At height one the constant term is delta_ij+Phi_ij(s).
Thus Phi is fixed by the same actual E and the same physical cusp scalings. -/
def scatteringMatrix (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ) (s : ℂ) :
    Matrix (Fin C.count) (Fin C.count) ℂ :=
  fun i j=>(∫x : ℝ in Icc (0 : ℝ) 1,
    E j s (Cusps.horocyclePoint Γ (C.scaling i) x ⟨1,by norm_num⟩))-
      if i=j then 1 else 0

def scatteringDeterminant (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ) (s : ℂ) : ℂ :=
  (scatteringMatrix Γ C E s).det

/-- The exact four source heat terms. The point spectral measure is the
FULL point spectrum of the literal closed differential graph, including
zero and embedded L2 modes. The Gamma derivative is complex, with its
real part in the parabolic density, and no exp(-z/4) is removed. -/
def regularizedSpectralHeat (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (z : ℂ) : ℂ :=
  (∫lam : ℝ,Complex.exp (-z*(lam : ℂ))
    ∂PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG))-
  (1/(4*(Real.pi : ℂ)))*(∫r : ℝ,
    Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))*
      (deriv (scatteringDeterminant Γ C E) ((1/2 : ℂ)+(r : ℂ)*Complex.I)/
        scatteringDeterminant Γ C E ((1/2 : ℂ)+(r : ℂ)*Complex.I)))+
  ((C.count : ℂ)/(2*(Real.pi : ℂ)))*(∫r : ℝ,
    Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))*
      (((deriv Complex.Gamma (1+(r : ℂ)*Complex.I)/
        Complex.Gamma (1+(r : ℂ)*Complex.I)).re+Real.log 2 : ℝ) : ℂ))-
  (((C.count : ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)*Complex.exp (-z/4)

/-- UNINHABITED candidate: independently classical exact Selberg heat input.
It contains NO limit, tail, count, WP expectation, signed variation or
paper-specific large-parameter conclusion. Compact/count-zero is included. -/
def ClassicalActualSelbergHeatTarget
    (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) : Prop :=
  EisensteinIdentification Γ C E → OrbitSurface.area Γ univ≠⊤ →
  ∀z : ℂ,0<z.re →
    Integrable (fun lam : ℝ=>Complex.exp (-z*(lam : ℂ)))
      (PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)) ∧
    Integrable (fun r : ℝ=>Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))*
      (deriv (scatteringDeterminant Γ C E) ((1/2 : ℂ)+(r : ℂ)*Complex.I)/
        scatteringDeterminant Γ C E ((1/2 : ℂ)+(r : ℂ)*Complex.I))) ∧
    Integrable (fun r : ℝ=>Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))*
      (((deriv Complex.Gamma (1+(r : ℂ)*Complex.I)/
        Complex.Gamma (1+(r : ℂ)*Complex.I)).re+Real.log 2 : ℝ) : ℂ)) ∧
    regularizedSpectralHeat Γ C E hG z=
      ((OrbitSurface.area Γ univ).toReal : ℂ)*hyperbolicPlaneHeatDensity z+
        actualHeatOrbitalTail Γ (fun _=>0) z

end WP.V5.Stage1.RegularizedHeat.SourceProposal
