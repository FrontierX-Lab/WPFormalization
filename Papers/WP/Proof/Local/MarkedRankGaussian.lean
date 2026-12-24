import Papers.WP.Proof.Local.MarkedRankQuadratic

/-! Gaussian replacement by a continuous test of interval minima. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

def pathQuad (b : J → ℝ) (x : J → I) (f : C(I, ℝ)) :=
  quadratic b (fun j k => varianceRatio * (originalOrdinaryPhysicalArityScale *
    intervalMin (x j) (x k) f))

def kernelDiff (b : J → ℝ) (x : J → I) (N : ℕ) (z : Word → ℂ) (t : FiniteTree) : ℂ :=
  let w := ordinaryMarkedWordReadout t
  z w * ((gaussFactor (rankQuad b x N w) : ℂ) -
    (gaussFactor (pathQuad b x (originalOrdinaryTreeArityPath t)) : ℂ))

theorem kernelDiff_bound (b : J → ℝ) (x : J → I) (N : ℕ) (z : Word → ℂ)
    (hz : ∀ w, ‖z w‖ ≤ 1) (t : FiniteTree) : ‖kernelDiff b x N z t‖ ≤ 2 := by
  unfold kernelDiff
  dsimp only
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans
    ((norm_sub_le _ _).trans ?_)
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (gaussFactor_bound _) (gaussFactor_bound _)).trans (by norm_num)

theorem kernelDiff_small (b : J → ℝ) (x : J → I) (N : ℕ) (z : Word → ℂ)
    (hz : ∀ w, ‖z w‖ ≤ 1) (t : FiniteTree) (a : ℝ) (ht : t ∉ kernelError N a) :
    ‖kernelDiff b x N z t‖ ≤ normSum b ^ 2 * (varianceRatio * a) := by
  unfold kernelDiff
  dsimp only
  rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,rankQuad_eq]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hz _)).trans
    ((gaussFactor_lip _ _).trans (quadratic_difference _ _ _ _ ?_))
  intro j k
  rw [← mul_sub,abs_mul,abs_of_nonneg varianceRatio_nonneg]
  exact mul_le_mul_of_nonneg_left
    (le_of_not_gt fun h => ht ⟨x j,x k,h.le⟩) varianceRatio_nonneg

theorem kernelDiff_integral (b : J → ℝ) (x : J → I)
    (z : ℕ → Word → ℂ) (hz : ∀ N w, ‖z N w‖ ≤ 1) :
    Tendsto (fun n : ℕ => ∫ t, kernelDiff b x (n+1) (z (n+1)) t
      ∂ChildLaw.conditionedChild (n+1)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let L := normSum b ^ 2 * varianceRatio
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg _) varianceRatio_nonneg
  let a := ε / (2 * (L+1))
  have ha : 0 < a := by unfold a; positivity
  have hc : normSum b ^ 2 * (varianceRatio * a) ≤ ε / 2 := by
    rw [← mul_assoc]
    change L * a ≤ _
    unfold a
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [(kernelError_vanishes a ha).eventually
    (gt_mem_nhds (by positivity : 0 < ε/4))] with n hn
  let N := n+1
  let μ := ChildLaw.conditionedChild N
  have : IsProbabilityMeasure μ := ChildLaw.conditionedChild_probability _ (Nat.succ_pos n)
  let A := toMeasurable μ (kernelError N a)
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hμ : μ.real A < ε/4 := by
    unfold Measure.real A
    rw [measure_toMeasurable]
    exact hn
  let F : FiniteTree → ℝ := A.indicator fun _ => 2
  have hF : Integrable F μ := (integrable_const _).indicator hA
  have hb (t : FiniteTree) :
      ‖kernelDiff b x N (z N) t‖ ≤ ε/2 + F t := by
    by_cases ht : t ∈ A
    · rw [show F t = 2 from indicator_of_mem ht _]
      exact (kernelDiff_bound _ _ _ _ (hz _) _).trans (by linarith)
    rw [show F t = 0 from indicator_of_notMem ht _, add_zero]
    exact (kernelDiff_small _ _ _ _ (hz _) _ a
      (fun h => ht (subset_toMeasurable μ _ h))).trans hc
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((integrable_const _).add hF) (ae_of_all _ hb)) ?_
  change (∫ x, ε/2 + F x ∂μ) < ε
  rw [integral_add (integrable_const _) hF,integral_const]
  unfold F
  rw [integral_indicator hA,setIntegral_const,probReal_univ,one_smul,smul_eq_mul]
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
