import Papers.WP.Proof.Spectral.V5UnboundedSpectrum

noncomputable section
set_option autoImplicit false
open Filter
open scoped ENNReal Topology
namespace WP.V5.Spectral.OperatorFormCore

/-- The canonical extended form, determined by the operator itself. This
is the SAME dual supremum as ActualDualEnergy, without a geometric parameter. -/
def dualEnergy {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
 (A:E →ₗ.[ℂ] E) (u:E):ℝ≥0∞:=
 ⨆v:A.domain,ENNReal.ofReal
   (2*(inner ℂ u (A v)).re-(inner ℂ (v:E) (A v)).re)

/-- A purely ordinary operator/form-core statement. The core is an
ACTUAL subspace of the operator graph, with the same graph closure.
No source-specific Sobolev density or filling result is a premise/result. -/
def NonnegativeSelfAdjointFormCoreTarget:Prop:=
 ∀ (E:Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   (A:E →ₗ.[ℂ] E), IsSelfAdjoint A →
   (∀v:A.domain,0 ≤ (inner ℂ (v:E) (A v)).re) →
   ∀ (D:Submodule ℂ (E×E)),D ≤ A.graph → D.topologicalClosure=A.graph →
   ∀u:E,dualEnergy A u<⊤ →
   ∃p:ℕ→D,
    Tendsto (fun j=>(p j).val.1) atTop (nhds u) ∧
    Tendsto (fun j=>dualEnergy A (u-(p j).val.1)) atTop (nhds 0) ∧
    Tendsto (fun j=>dualEnergy A (p j).val.1) atTop (nhds (dualEnergy A u))

end WP.V5.Spectral.OperatorFormCore
