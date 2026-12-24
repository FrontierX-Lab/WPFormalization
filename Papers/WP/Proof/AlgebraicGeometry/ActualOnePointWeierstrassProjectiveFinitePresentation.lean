import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartQuotient

/-! Finite presentation of the actual short Weierstrass cubic over an arbitrary base ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R)

/-- A normalized affine chart has three generators and the two original chart relations. -/
theorem normalizedChart_finitePresentation (j : Fin 3) :
    Algebra.FinitePresentation R (normalizedChartRing R A B j) := by
  have h : (normalizedChartIdeal R A B j).FG := by
    unfold normalizedChartIdeal
    exact Submodule.fg_span (Set.finite_range _)
  exact Algebra.FinitePresentation.quotient h

private theorem chartToBase_locallyOfFinitePresentation (j : Fin 3) :
    LocallyOfFinitePresentation ((chartOpen R A B j).ι ≫ toBase R A B) := by
  let E := Proj.basicOpenIsoSpec (grading R A B) (variableClass R A B j)
    (variableClass_degree_one R A B j) Nat.zero_lt_one
  let f := Spec.map (CommRingCat.ofHom (chartGround R A B j))
  have h : (chartOpen R A B j).ι ≫ toBase R A B = E.hom ≫ f := by
    apply (cancel_epi E.inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact intoCurve_toBase R A B j
  let e := normalizedChartEquiv R A B j
  have hGround : e.symm.toRingHom.comp (algebraMap R (normalizedChartRing R A B j)) =
      chartGround R A B j := by
    apply RingHom.ext
    intro r
    exact e.symm_apply_eq.mpr (normalizedChartEquiv_ground R A B j r).symm
  have hAlgebra : (algebraMap R (normalizedChartRing R A B j)).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr (normalizedChart_finitePresentation R A B j)
  have hChart : (chartGround R A B j).FinitePresentation :=
    hGround ▸ (RingHom.FinitePresentation.of_bijective e.symm.bijective).comp hAlgebra
  let : LocallyOfFinitePresentation f := (LocallyOfFinitePresentation.SpecMap_iff _).mpr hChart
  rw [h]
  infer_instance

/-- The original projective cubic projection is locally of finite presentation over every base ring. -/
theorem toBase_locallyOfFinitePresentation : LocallyOfFinitePresentation (toBase R A B) := by
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @LocallyOfFinitePresentation)
    (f := toBase R A B) (chartOpen R A B) (chartOpen_cover R A B)
  exact chartToBase_locallyOfFinitePresentation R A B

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
