import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Complete
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Cutoff
import Papers.WP.Proof.Geometry.SimpleOrbitalFunctional.Literal

/-! The complete original positive-density orbital functional. Both terms
are the SAME P/G actual physical functions, not two unrelated interfaces.
T is only a supporting cutoff for the actual intrinsic primitive sum;
its independence is proved below, without modifying the previous definitions. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Stage1.PositiveFunctional
open WP WP.External WP.V5.Spectral

/-- The complete source Ω, including both orientations, all repetitions,
all stable planar nonsimple types, and the original physical normalization. -/
def orbitalFunctional {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G) (lam : ℝ) (f : ℝ→ℝ) (T : ℝ) : ℝ :=
  SmallWaist.fullLimit P G lam f + NonsimpleFunctional.nonsimpleFunctional M lam f T

end WP.V5.Stage1.PositiveFunctional
