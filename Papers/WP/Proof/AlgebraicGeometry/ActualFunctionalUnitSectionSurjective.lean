import Papers.WP.Proof.AlgebraicGeometry.ActualFunctionalUnitSection
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorMarkedIso

/-! Every global unit section of the actual dual sheaf comes from its genuine
whole unit-valued module functional. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1400000 in
-- The original module-Hom section on top is on the actual whole open scheme.
/-- Whole genuine dual-line sections are precisely the original whole
module functionals into the original unit line. -/
theorem actualFunctionalUnitSection_surjective {X : Scheme.{0}} (M : X.Modules) :
    Function.Surjective (actualFunctionalUnitSection (M := M)) := by
  intro t
  let U : X.Opens := ⊤
  let : IsIso U.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top U.ι
    (Scheme.Opens.opensRange_ι U)
  let f : U.toScheme ≅ X := asIso U.ι
  let P := Scheme.Modules.restrictFunctor U.ι
  let E := (actualModulePushforwardEquiv f).symm
  let ν : P ≅ E.functor :=
    Scheme.Modules.restrictFunctorIsoPullback U.ι ≪≫
      (Scheme.Modules.pullbackPushforwardAdjunction U.ι).leftAdjointUniq E.toAdjunction
  let : P.Full := Functor.Full.of_iso ν.symm
  let S := homSectionSchemeEquiv X M (unit X) U
  let a := actualGlobalUnitSectionEquiv (homSheaf X M (unit X)) t
  obtain ⟨g,hg⟩ := P.map_surjective (S a)
  refine ⟨g, (actualGlobalUnitSectionEquiv (homSheaf X M (unit X))).injective ?_⟩
  rw [actualGlobalUnitSectionEquiv_apply, actualFunctionalUnitSection_atTop]
  apply S.injective
  exact (homSectionSchemeEquiv_over X g U).trans hg

end WP.AlgebraicGeometry.MarkedCurves
