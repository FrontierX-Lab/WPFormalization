import Papers.WP.Proof.RandomGeometry.V5BCNative.ClassicalLocalConvolution.BaseCases
import Papers.WP.Proof.RandomGeometry.V5BCNative.Convolution.SizePushforward

/-! Transfer the fixed lattice convolution estimate to the actual tree child
product law via its size pushforward, including the zero- and one-child cases. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.Convolution
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope
open WP.V5.ClassicalLocalConvolution

theorem actualNatConvolution_eq (K : ℕ) : natConvolution ordinarySizeLaw K = sizeConvolution K := by
  rw [natConvolution,← sizeConvolution_eq_size_product]

theorem actual_zero_ratio_limit :
    Tendsto (fun n : ℕ => (convolutionMass 0 n).toReal / (ordinaryLeafMass n).toReal)
      atTop (𝓝 (0:ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [convolutionMass_zero,show n≠0 by omega]

theorem actual_one_ratio_limit :
    Tendsto (fun n : ℕ => (convolutionMass 1 n).toReal / (ordinaryLeafMass n).toReal)
      atTop (𝓝 (1:ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hf := ENNReal.toReal_pos (ne_of_gt (NativeQ.ordinaryLeafMass_pos n (by omega)))
    (ordinaryLeafMass_ne_top n)
  simp [convolutionMass_one,div_self hf.ne']

theorem actual_fixedK_ratio_limit_ge_two [IsProbabilityMeasure ordinaryChildLaw]
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (K : ℕ) (hK : 2≤K) :
    Tendsto (fun n : ℕ => (convolutionMass K n).toReal / (ordinaryLeafMass n).toReal)
      atTop (𝓝 (K:ℝ)) := by
  have hR : Tendsto (fun n : ℕ => (ordinarySizeLaw {n}).toReal / (n:ℝ)^(-((3:ℝ)/2)))
      atTop (𝓝 c) := by simpa only [ordinarySizeLaw_atom] using hReg
  have h := classical_fixed_local_convolution ordinarySizeLaw c hc hR K hK
  simpa only [actualNatConvolution_eq,ordinarySizeLaw_atom,convolutionMass] using h

theorem actual_fixedK_ratio_limit [IsProbabilityMeasure ordinaryChildLaw]
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (K : ℕ) :
    Tendsto (fun n : ℕ => (convolutionMass K n).toReal / (ordinaryLeafMass n).toReal)
      atTop (𝓝 (K:ℝ)) := by
  cases K with
  | zero => simpa using actual_zero_ratio_limit
  | succ K =>
    cases K with
    | zero => simpa using actual_one_ratio_limit
    | succ K => exact actual_fixedK_ratio_limit_ge_two c hc hReg _ (by omega)

end WP.V5.Brownian.BC.Convolution
