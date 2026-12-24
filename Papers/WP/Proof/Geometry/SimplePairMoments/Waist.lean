import Papers.WP.Proof.Geometry.SimplePairMoments.DiagonalLimit
import Papers.WP.Proof.Geometry.SimplePairMoments.DisjointIntegration

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SimplePairs
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include T MI in
/-- Source appN419: the original actual ordered-pair diagonal, with the
complete repetition weight on CLOSED [d,T], is O(g). -/
theorem truncated_diagonal_linear_bound (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (_heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    ∃M : ℝ,0<M ∧ ∀ᶠj in atTop,
      0≤(∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        diagonalWeightSum H X Tmax ((Icc d Tmax).indicator (simpleWaistWeight W))
          ((Icc d Tmax).indicator (simpleWaistWeight W)) ∂wpProbability G (gs j) (ns j)) ∧
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        diagonalWeightSum H X Tmax ((Icc d Tmax).indicator (simpleWaistWeight W))
          ((Icc d Tmax).indicator (simpleWaistWeight W)) ∂wpProbability G (gs j) (ns j))≤M*(gs j : ℝ) := by
  by_cases hT : 0≤Tmax
  · obtain ⟨hf,C,_hC,hbound⟩ := WP.V5.Stage1.PositivePlanar.Weighted.truncated_waist_test W hsmooth hsupport d Tmax hd
    exact diagonalWeightSum_linear_bound H T MI gs ns hg lam hlam hdensity Tmax hT _ hf C hbound
  · have he : Icc d Tmax=∅ := Icc_eq_empty_of_lt ((lt_of_not_ge hT).trans hd)
    refine ⟨1,by norm_num,Eventually.of_forall fun j => ?_⟩
    simp only [he,Set.indicator_empty,diagonalWeightSum_eq_single,mul_zero,simpleSum,
      Finset.sum_const_zero,integral_zero,one_mul]
    exact ⟨le_rfl,Nat.cast_nonneg _⟩

include T MI in
/-- Genuine diagonal SECOND-MOMENT remainder at g^2 scale, preserving
the original full repetitions, endpoints and arbitrary finite prefix. The
disjoint leading term and intersecting-pair rate are separate obligations. -/
theorem truncated_diagonal_second_scale_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (_heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        diagonalWeightSum H X Tmax ((Icc d Tmax).indicator (simpleWaistWeight W))
          ((Icc d Tmax).indicator (simpleWaistWeight W))
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop (𝓝 0) := by
  by_cases hT : 0≤Tmax
  · obtain ⟨hf,C,_hC,hbound⟩ := WP.V5.Stage1.PositivePlanar.Weighted.truncated_waist_test W hsmooth hsupport d Tmax hd
    exact diagonalWeightSum_second_scale_zero H T MI gs ns hg lam hlam hdensity Tmax hT _ _ hf hf C C hbound hbound
  · have he : Icc d Tmax=∅ := Icc_eq_empty_of_lt ((lt_of_not_ge hT).trans hd)
    simp only [he,Set.indicator_empty,diagonalWeightSum_eq_single,mul_zero,simpleSum,
      Finset.sum_const_zero,integral_zero,zero_div]
    exact tendsto_const_nhds

end WP.V5.Stage1.SimplePairs
