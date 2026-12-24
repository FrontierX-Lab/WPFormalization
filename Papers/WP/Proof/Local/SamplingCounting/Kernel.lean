import Papers.WP.Proof.Local.SamplingCounting.Global
import Papers.WP.Proof.Local.SamplingCounting.CoverKernel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
namespace WP.V5.Local.SamplingCounting
open WP.V5.Local WP.V5.Local.Representation

/-- The fixed literal subgroup-counting kernel. Its measure-valued
measurability was PROVED from the actual Chabauty topology. -/
def subgroupCountingKernel : Kernel SurfaceGroup PSL2 where
  toFun Gamma := subgroupCounting Gamma.val
  measurable' := measurable_subgroupCounting

@[simp] theorem subgroupCountingKernel_apply (Gamma : SurfaceGroup) :
    subgroupCountingKernel Gamma = subgroupCounting Gamma.val := rfl

instance subgroupCountingKernel_sfinite : IsSFiniteKernel subgroupCountingKernel := by
  apply isSFiniteKernel_of_finiteCover subgroupCountingKernel (compactCovering PSL2)
    (fun n => (isCompact_compactCovering PSL2 n).isClosed.measurableSet)
    (iUnion_compactCovering PSL2)
  intro Gamma n
  exact windowCounting_isFinite Gamma (compactCovering PSL2 n) (compactCovering PSL2 n)
    (isCompact_compactCovering PSL2 n) Subset.rfl

end WP.V5.Local.SamplingCounting
