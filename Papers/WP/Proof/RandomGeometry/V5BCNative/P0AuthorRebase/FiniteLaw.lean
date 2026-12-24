import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.Domains

/-! The unnormalized critical law for the finite children. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

def finiteLaw (θ : ℝ) : Measure FiniteTree :=
  ENNReal.ofReal (Fcrit θ) • criticalTreeMeasure θ

theorem measurable_finiteLaw : Measurable finiteLaw := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [finiteLaw, Measure.smul_apply, smul_eq_mul]
  exact Followup.measurable_Fcrit.ennreal_ofReal.mul
    ((Measure.measurable_coe hA).comp Followup.measurable_criticalTreeMeasure)

end WP.V5.Brownian.BC.P0AuthorRebase
