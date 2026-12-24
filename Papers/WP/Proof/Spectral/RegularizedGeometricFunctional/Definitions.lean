import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Complete

/-! The original scalar geometric functional from the regularized source.
Only theta>=0 is asserted; its negative-axis totalization has no paper role.
No heat/spectral measure, tail or continuity result is an input field. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Stage1.RegularizedGeometric
open WP WP.External WP.V5.Spectral

def geometricFunctional {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G) (theta : ℝ) (f : ℝ→ℝ) (T : ℝ) : ℝ :=
  if 0<theta then theta*PositiveFunctional.orbitalFunctional M theta⁻¹ f T
  else OrbitalEndpoint.criticalOrbitalFunctional M f T

lemma geometricFunctional_zero {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G) (f : ℝ→ℝ) (T : ℝ) :
    geometricFunctional M 0 f T=OrbitalEndpoint.criticalOrbitalFunctional M f T := by
  simp only [geometricFunctional,lt_self_iff_false,ite_false]

lemma geometricFunctional_pos {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (M : HuangBorderedModuliFamily.{u,v,w} G) (theta : ℝ) (htheta : 0<theta)
    (f : ℝ→ℝ) (T : ℝ) :
    geometricFunctional M theta f T=theta*PositiveFunctional.orbitalFunctional M theta⁻¹ f T := by
  exact ite_eq_left htheta

end WP.V5.Stage1.RegularizedGeometric
