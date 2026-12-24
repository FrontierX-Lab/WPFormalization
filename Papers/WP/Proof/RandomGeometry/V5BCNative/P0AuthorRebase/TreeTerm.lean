import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.Split

/-! Ordinary and marked terms on an actual red angular cell. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

def treeTerm (θ : ℝ) (s : Shape) (A : FiniteTree → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ordinaryQ ^ s.numLeaves *
    ∫⁻ x, ∫⁻ f, A (graft s x f)
      ∂(Measure.pi (fun _ : LeafNodeIndex s => criticalTreeMeasure (Real.pi / 2)))
      ∂chamber true θ s

def markedTerm (S : ClassicalSpineSource FixedCutProduct.halfType)
    (θ : ℝ) (s : Shape) (A : Trajectory → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (H (Real.pi / 2)) / ENNReal.ofReal ordinaryQ *
    (ENNReal.ofReal ordinaryQ ^ s.numLeaves *
      ∑ i : LeafNodeIndex s, ∫⁻ x, ∫⁻ f, ∫⁻ v, A (assemble s x i f v.val)
        ∂S.probability
        ∂(Measure.pi (fun _ : LeafNodeIndex s => criticalTreeMeasure (Real.pi / 2)))
        ∂chamber true θ s)

end WP.V5.Brownian.BC.P0AuthorRebase
