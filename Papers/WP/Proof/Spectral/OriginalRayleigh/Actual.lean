import Papers.WP.Proof.Spectral.OriginalRayleigh.FiniteFamily
import Papers.WP.Proof.Spectral.ZeroModes.ClosedSymmetry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.OriginalRayleigh
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

/-- The actual closed operator inherits the compact-core Green symmetry. -/
lemma source_formal_adjoint :
    (ActualOperator.laplacian Γ hG).IsFormalAdjoint (ActualOperator.laplacian Γ hG) :=
  ActualOperator.laplacian_formal_adjoint_of_compact_core Γ hG

theorem source_energy_eq_domain_inner (u:(ActualOperator.laplacian Γ hG).domain) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (u:ActualPDE.L2Space Γ)=
      ENNReal.ofReal (inner ℂ (u:ActualPDE.L2Space Γ) ((ActualOperator.laplacian Γ hG) u)).re :=
  actual_energy_eq_domain_inner Γ hG (source_formal_adjoint Γ hG)
    (ActualOperator.laplacian_nonnegative Γ hG) u

/-- The actual original OLD Rayleigh premise needed by modified geometry
is now PROVED for ALL coefficients of ANY true finite orthonormal
low-eigenfamily. Caller supplies eigenvectors/energies, never an energy
or desired count estimate. The two exact standard operator inputs are
isolated existing owners, with no new mathematical admission. -/
theorem source_finite_eigenfamily_rayleigh {ι:Type*} [Fintype ι]
    (u:ι→(ActualOperator.laplacian Γ hG).domain) (lam:ι→ℝ)
    (hu:∀i,(ActualOperator.laplacian Γ hG) (u i)=(lam i:ℂ) • (u i:ActualPDE.L2Space Γ))
    (ho:Orthonormal ℂ (fun i=>(u i:ActualPDE.L2Space Γ)))
    (s : ℝ) (hupper : ∀ i, lam i ≤ s) (c:ι→ℂ) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG ((∑i,c i • u i):ActualPDE.L2Space Γ)≤
      ENNReal.ofReal s*ENNReal.ofReal (‖((∑i,c i • u i):ActualPDE.L2Space Γ)‖^2) :=
  actual_finite_eigenfamily_rayleigh Γ hG (source_formal_adjoint Γ hG)
    (ActualOperator.laplacian_nonnegative Γ hG) u lam hu ho s hupper c
end WP.V5.Spectral.OriginalRayleigh
