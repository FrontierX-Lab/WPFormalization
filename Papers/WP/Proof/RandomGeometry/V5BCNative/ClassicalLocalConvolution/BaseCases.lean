import Papers.WP.Proof.RandomGeometry.V5BCNative.ClassicalLocalConvolution.Source

/-! The degenerate convolution measure at zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.ClassicalLocalConvolution

theorem natConvolution_zero (μ : Measure ℕ) : natConvolution μ 0 = Measure.dirac 0 := by
  have hf : (fun c : Fin 0 → ℕ => ∑ i, c i) = fun _ => 0 := by funext c; simp
  rw [natConvolution,hf,Measure.map_const,Measure.pi_empty_univ]
  simp

end WP.V5.ClassicalLocalConvolution
