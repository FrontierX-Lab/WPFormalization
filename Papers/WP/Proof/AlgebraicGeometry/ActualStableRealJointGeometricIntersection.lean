import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricKappa
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCanonicalNef

/-! Both original pairing fields on the same family, with no extra forgetful hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External
variable {g n : ℕ}


theorem cohomologyData_transform (g n : ℕ) (d : Fin n → ℕ)
    (hs : WP.Stable g n) (hd : ∑ i, d i ≤ WP.dimension g n) :
    mixedIntegral (cohomologyData g n) (WP.dimension g n - ∑ i, d i) d /
      (WP.dimension g n - ∑ i, d i).factorial = geometricKappaSum g (List.ofFn d) := by
  rw [mixed_identity hs cohomologyData cohomologyData_atlas]
  exact geometric_kappa_transform g n d hs hd

variable (b : Descendant.PrimitiveBoundary)

def geometricIntersection : IntersectionRealization.{0} (actualPsiTheory b) where
  classes := cohomologyData
  pure_identification g n d hs ht := by
    have h := cohomologyData_pure hs d
    rw [mixedIntegral, pow_zero, one_mul] at h
    exact h.trans (actualPureIdentification g n d hs ht)
  kappa_psi_transform g n d hs hd := cohomologyData_transform g n d hs hd

theorem geometricIntersection_agrees (f : PositiveColumns) :
    geometricIntersection b = canonicalIntersection b f := rfl

theorem geometricIntersection_germ :
    geometricIntersection b =
      germIntersection cohomologyData cohomologyData_atlas
        (fun _ _ hs => Drop.Extension.forgetful_actual hs)
        (sorted_of_boundary b) (actualPsiTheory b) := rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
