import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.NormalBound
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace WP.V5.Spectral.NetLowCount
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

/-- Smoothness of finite actual linear combinations, in the original atlas. -/
theorem smooth_finite_combination {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : I→C(X,ℝ)) (hf : ∀ i, IsSmoothRealFunction X G (f i)) (c : I→ℝ) :
    IsSmoothRealFunction X G (Fintype.linearCombination ℝ f c) := by
  let := G.charts
  refine ⟨(Fintype.linearCombination ℝ f c).continuous,?_⟩
  intro j
  simp only [Fintype.linearCombination_apply,ContinuousMap.coe_sum,ContinuousMap.coe_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change ContDiffOn ℝ ∞
    (fun z : ℂ => ∑ i : I, c i * f i ((G.atlas.chart j).symm z)) (G.atlas.chart j).target
  exact ContDiffOn.sum (fun i _ => contDiffOn_const.mul ((hf i).2 j))

/-- The actual first coordinate derivative of a finite combination. -/
theorem chart_derivative_finite_combination {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : I→C(X,ℝ)) (hf : ∀ i, IsSmoothRealFunction X G (f i)) (c : I→ℝ)
    (p : X) (v : ℂ) :
    letI := G.charts
    realChartDerivative X G (Fintype.linearCombination ℝ f c)
      (chartIndex G.atlas p) ((G.atlas.chart (chartIndex G.atlas p)) p) v =
      ∑ i : I, c i * realChartDerivative X G (f i)
        (chartIndex G.atlas p) ((G.atlas.chart (chartIndex G.atlas p)) p) v := by
  let := G.charts
  let j := chartIndex G.atlas p
  let z := (G.atlas.chart j) p
  have hz : z∈(G.atlas.chart j).target := (G.atlas.chart j).map_source (chartIndex_mem G.atlas p)
  have hd (i : I) : DifferentiableAt ℝ (fun q : ℂ => f i ((G.atlas.chart j).symm q)) z :=
    (((hf i).2 j).contDiffAt ((G.atlas.chart j).open_target.mem_nhds hz)).differentiableAt (by simp)
  dsimp only [realChartDerivative]
  simp only [Fintype.linearCombination_apply,ContinuousMap.coe_sum,ContinuousMap.coe_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change fderiv ℝ (fun q : ℂ => ∑ i : I, c i * f i ((G.atlas.chart j).symm q)) z v = _
  rw [fderiv_fun_sum (fun i _ => (hd i).const_mul (c i))]
  simp only [_root_.sum_apply, fderiv_const_mul (hd _) _, _root_.smul_apply,
    smul_eq_mul]
  rfl

/-- Exact tensor-energy expansion for actual finite combinations. -/
theorem gradient_finite_combination {I : Type*} [Fintype I]
    (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : I→C(X,ℝ)) (hf : ∀ i, IsSmoothRealFunction X G (f i)) (c d : I→ℝ) (p : X) :
    gradientPairDensity X G (Fintype.linearCombination ℝ f c)
      (Fintype.linearCombination ℝ f d) p =
      ∑ i : I, ∑ j : I, c i*d j*gradientPairDensity X G (f i) (f j) p := by
  let := G.charts
  dsimp only [gradientPairDensity]
  simp only [chart_derivative_finite_combination X G f hf]
  simp only [div_eq_mul_inv,add_mul,Finset.sum_mul,Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end WP.V5.Spectral.NetLowCount
