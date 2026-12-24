import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMassRecursion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Positive labelled totals suffice for all original descendant and pairing fields. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading

namespace Leading.MassIdentity

variable (h : MassIdentity)

def theory : WP.PsiTheory :=
  germTheory _ cohomologyData_atlas (fun _ _ hs => Drop.Extension.forgetful_actual hs) h.sorted

theorem theory_psi : h.theory.psi = geometricPsi := rfl

include h in
theorem signed_eq (P : WP.PsiTheory) : geometricPsi = P.psi :=
  germ_signed_all _ cohomologyData_atlas
    (fun _ _ hs => Drop.Extension.forgetful_actual hs) h.sorted P

def realization (P : WP.PsiTheory) : IntersectionRealization.{0} P :=
  germIntersection _ cohomologyData_atlas
    (fun _ _ hs => Drop.Extension.forgetful_actual hs) h.sorted P

theorem common_classes (P : WP.PsiTheory) :
    (h.realization P).classes = cohomologyData := rfl

end Leading.MassIdentity

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
