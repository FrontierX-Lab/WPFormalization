import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZTransform
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPsiAssembly

/-! Supply the two actual pairing fields independently of the WP class comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External

variable (b : Descendant.PrimitiveBoundary) (D : ∀ g n, DMClasses.{0} g n)
  (H : OnJointAtlas D) (f : PositiveColumns)

def actualJointIntersection : IntersectionRealization.{0} (actualPsiTheory b) where
  classes := D
  pure_identification g n d hs ht := by
    have he := mixed_identity hs D H 0 d
    rw [mixedIntegral, pow_zero, one_mul, actual_pure] at he
    exact he.trans (actualPureIdentification g n d hs ht)
  kappa_psi_transform g n d hs hd := by
    rw [mixed_identity hs D H]
    exact actualKappaPsiTransform f g n d hs hd

theorem actualJointIntersection_germ :
    actualJointIntersection b D H f =
      germIntersection D H f.forgetful (sorted_of_boundary b) (actualPsiTheory b) := rfl

theorem actualJointIntersection_physical (h : PositiveApproximation) :
    actualJointIntersection b _ (physical_atlas h.all) f =
      (actualPsiGeometry b h f).toIntersectionRealization := rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
