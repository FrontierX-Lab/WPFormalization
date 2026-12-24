import Papers.WP.Proof.Local.MarkedRankKernel

/-! Uniform probabilistic control of the physical overlap kernel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

local instance rankKernelSpace : MeasurableSpace C(I, ℝ) := borel _
local instance rankKernelBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

def kernelError (N : ℕ) (ε : ℝ) : Set FiniteTree :=
  {t | ∃ x y : I, ε ≤ |physicalKernel N t x y - originalOrdinaryPhysicalArityScale *
    intervalMin x y (originalOrdinaryTreeArityPath t)|}

theorem kernelError_vanishes (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (ChildLaw.conditionedChild (n+1)).real (kernelError (n+1) ε))
      atTop (𝓝 0) := by
  let c := actualBlackMutantPhysicalLengthMean + 1 + originalOrdinaryPhysicalArityScale
  have hc : 0 < c := add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos mean_nonneg one_pos) rankScale_nonneg
  let a := ε / (2 * c)
  have ha : 0 < a := by unfold a; positivity
  have hac : c * a < ε := by
    unfold a
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  let p : ProbabilityMeasure C(I, ℝ) := ⟨Measure.dirac 0,inferInstance⟩
  have hp := originalOrdinaryPhysicalArityScale_error p a ha
  have hd := (discrepancy_vanishes a ha).comp (tendsto_add_atTop_nat 1)
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hq : 0 < η / 3 := by positivity
  filter_upwards [hp.eventually (gt_mem_nhds hq),hd.eventually (gt_mem_nhds hq),
    rank_min_modulus a _ ha hq] with n h₁ h₂ h₃
  let N := n+1
  let μ := ChildLaw.conditionedChild N
  have : IsProbabilityMeasure μ := ChildLaw.conditionedChild_probability N (Nat.succ_pos _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_))
    (lt_of_le_of_lt ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
    (lt_of_lt_of_le (add_lt_add (add_lt_add h₁ h₂) h₃) (by linarith)))
  filter_upwards [length_ge_leaves N] with t hw
  rintro ⟨x,y,hxy⟩
  by_contra he
  refine (not_lt.mpr hxy) (lt_of_le_of_lt (kernel_bound (Nat.succ_pos n) t hw
    (fun h => he (.inl (.inr h))) ?_ x y ?_) hac)
  · exact le_of_not_gt fun h => he (.inl (.inl h.le))
  exact le_of_not_gt fun h => he (.inr ⟨x,y,h⟩)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
