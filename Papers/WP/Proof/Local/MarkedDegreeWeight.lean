import Papers.WP.Proof.Local.MarkedMeshUniform
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeHigherMoments

/-! The expected arity cost per generation under the original marked law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def degreeCost (m : ℕ × ℕ) := ENNReal.ofReal (|(m.1:ℝ) - 1| ^ 64)

def generationCost : ℕ → MarkedSpatialShape → ℝ≥0∞
  | 0, .node m _ => degreeCost m
  | d+1, .node _ q => ∑ i, generationCost d (q i)

def costMean := ∫⁻ m, degreeCost m ∂actualBCMarkedOffspring

theorem costMean_finite : costMean ≠ ∞ :=
  (actualBCMarkedOffspring_increment_abs_pow_integrable 64).lintegral_lt_top.ne

theorem generationCost_zero : weight (generationCost 0) = costMean := by
  let := originalOrdinaryMarkedWordLaw_probability
  let F (w : Word) := degreeCost (w.headD (0,0))
  have hh : liftWeight (generationCost 0) =ᵐ[originalOrdinaryMarkedWordLaw] F := by
    filter_upwards [originalOrdinaryMarkedWordLaw_ae_reads] with w hw
    obtain ⟨⟨m,q⟩,rfl⟩ := decode w hw
    rw [liftWeight_code]
    rfl
  rw [weight,lintegral_congr_ae hh,originalOrdinaryMarkedWordLaw_eq_marked_mixture,
    lintegral_sum_measure,costMean,lintegral_countable']
  apply tsum_congr
  intro m
  rw [lintegral_smul_measure,smul_eq_mul,ordinaryIndependentMarkedWord,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    actualBCMarkedOffspring_atom]
  simp [F,ordinaryJoinMarkedWord,mul_comm]

theorem generationCost_mean (d : ℕ) : weight (generationCost d) = costMean := by
  induction d with
  | zero => exact generationCost_zero
  | succ d ih =>
    rw [weight_branch _ (fun _ _ => generationCost d) (fun m q => by rw [generationCost])]
    simp only [ih]
    symm
    conv_lhs => rw [← one_mul costMean,← oneStep_one,oneStep,← ENNReal.tsum_mul_right]
    simp only [mul_assoc,Finset.sum_mul,one_mul]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
