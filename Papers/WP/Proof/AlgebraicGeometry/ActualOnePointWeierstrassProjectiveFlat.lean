import Mathlib.Algebra.Polynomial.Basis
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartPresentation

/-! Flatness of the actual projective short cubic from its two covering affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R) (j : Fin 3)

private theorem chart_flat_of_algebra {S : Type*} [CommRing S] [Algebra R S]
    [Algebra (Polynomial R) S] [IsScalarTower R (Polynomial R) S] [Module.Free (Polynomial R) S]
    (e : chartRing R A B j ≃+* S) (he : ∀ r, e (chartGround R A B j r) = algebraMap R S r) :
    Flat ((chartOpen R A B j).ι ≫ toBase R A B) := by
  let E := Proj.basicOpenIsoSpec (grading R A B) (variableClass R A B j)
    (variableClass_degree_one R A B j) Nat.zero_lt_one
  let f := Spec.map (CommRingCat.ofHom (chartGround R A B j))
  have h : (chartOpen R A B j).ι ≫ toBase R A B = E.hom ≫ f := by
    apply (cancel_epi E.inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact intoCurve_toBase R A B j
  rw [h]
  have he' : e.symm.toRingHom.comp (algebraMap R S) = chartGround R A B j := by
    apply RingHom.ext
    intro r
    exact e.symm_apply_eq.mpr (he r).symm
  let : Module.Free R (Polynomial R) := Module.Free.of_basis (Polynomial.basisMonomials R)
  have hBase : (algebraMap R S).Flat :=
    RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans R (Polynomial R) S)
  have hChart : (chartGround R A B j).Flat :=
    he' ▸ hBase.comp (RingHom.Flat.of_bijective e.symm.bijective)
  let : Flat f := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hChart
  infer_instance

variable [Nontrivial R]

/-- The genuine `Proj` family of short Weierstrass cubics is flat over the original coefficient base. -/
theorem toBase_flat : Flat (toBase R A B) := by
  let U : Bool → (projectiveCurve R A B).Opens := fun b =>
    if b then chartOpen R A B 2 else chartOpen R A B 1
  have hU : iSup U = ⊤ := by
    simpa [U, iSup_bool_eq, sup_comm] using markAndAffineCharts_cover R A B
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) (f := toBase R A B) U hU
  intro b
  cases b
  · let : Module.Free (Polynomial R) (yChartAlgebra A B) := Module.Free.of_basis (yChartAlgebra_basis A B)
    exact chart_flat_of_algebra R A B 1 (yChartEquiv R A B) (yChartEquiv_ground R A B)
  · let : Module.Free (Polynomial R) (zChartAlgebra A B) := Module.Free.of_basis (zChartAlgebra_basis A B)
    exact chart_flat_of_algebra R A B 2 (zChartEquiv R A B) (zChartEquiv_ground R A B)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
