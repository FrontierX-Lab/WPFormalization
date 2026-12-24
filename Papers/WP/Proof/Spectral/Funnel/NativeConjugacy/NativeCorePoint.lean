import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCoreArea

/-! Native coordinates on BOTH actual cores are composed with ONE actual
group conjugator. Native point/area transport is a conclusion, not a field. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.NativeCoreConjugacyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Spectral.QuotientConjugacyProof Set MeasureTheory
open WP.External.HyperbolicPacking
open scoped UpperHalfPlane MatrixGroups

variable {B E : BorderedGeometry.{u,v}} {Gamma Lambda : SurfaceGroup}

def nativePointIsometry (CS : CoreCoordinateRealization B.surface Gamma)
    (CU : CoreCoordinateRealization E.surface Lambda) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    B.surface.Point ≃ᵢ E.surface.Point := by
  letI:=metricSpaceFromSpecification Gamma CS.geometry
  letI:=metricSpaceFromSpecification Lambda CU.geometry
  exact CS.pointIsometry.symm.trans
    ((conjugateCoreIsometry Gamma Lambda C hC CS.geometry CU.geometry).trans CU.pointIsometry)

lemma nativePointIsometry_apply (CS : CoreCoordinateRealization B.surface Gamma)
    (CU : CoreCoordinateRealization E.surface Lambda) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) (x : B.surface.Point) :
    nativePointIsometry CS CU C hC x=CU.point (conjugateCoreEquiv Gamma Lambda C hC (CS.point.symm x)) := rfl

theorem nativePoint_measurePreserving (CS : CoreCoordinateRealization B.surface Gamma)
    (CU : CoreCoordinateRealization E.surface Lambda) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    MeasurePreserving (nativePointIsometry CS CU C hC) B.surface.area E.surface.area := by
  have hm:=(nativePointIsometry CS CU C hC).continuous.measurable
  refine ⟨hm,?_⟩
  rw [←CS.area_preserving.map_eq,Measure.map_map hm CS.area_preserving.measurable]
  have he : nativePointIsometry CS CU C hC ∘ CS.point=
      CU.point ∘ conjugateCoreEquiv Gamma Lambda C hC := by
    funext x
    change CU.point (conjugateCoreEquiv Gamma Lambda C hC (CS.point.symm (CS.point x)))=_
    rw [CS.point.symm_apply_apply]
    rfl
  rw [he]
  exact (CU.area_preserving.comp
    (conjugateCore_measurePreserving Gamma Lambda C hC CS.geometry CU.geometry)).map_eq

end WP.V5.Spectral.NativeCoreConjugacyProof
