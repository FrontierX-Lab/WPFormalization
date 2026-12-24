import Papers.WP.Proof.AlgebraicGeometry.ActualUnramifiedPrincipalStalk
import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies

/-! A smooth curve over a field has an integral actual stalk at every
smooth point, by its standard smooth chart of relative dimension one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Every actual stalk of a field-scheme smooth of relative dimension
one is a domain, by the actual étale chart to the polynomial line. -/
theorem actualSmoothCurve_stalk_isDomain {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 f] (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  obtain ⟨U, _, V, hV, hx, hle, hSmooth⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  have hTop : U = ⊤ := by
    apply top_unique
    intro u _
    rw [Subsingleton.elim u (f x)]
    exact hle hx
  subst U
  let R := CommRingCat.of K
  let t := (f.appLE (⊤ : (Spec R).Opens) V hle).hom
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm
  have hStd : (t.comp e.toRingHom).IsStandardSmoothOfRelativeDimension 1 :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).right t e hSmooth
  obtain ⟨a, _, ha⟩ := hStd.exists_etale_mvPolynomial
  let b := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm.toRingEquiv
  let j := Spec.map (CommRingCat.ofHom (a.comp b.toRingHom))
  let : Etale j := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.Etale.respectsIso.right a b ha)
  have hx' : x ∈ Set.range hV.fromSpec := by rwa [IsAffineOpen.range_fromSpec]
  obtain ⟨v, hv⟩ := hx'
  let : IsDomain ((Spec Γ(X, V)).presheaf.stalk v) := actualEtale_affineLineStalk_isDomain j v
  rw [← hv]
  let E := (asIso (hV.fromSpec.stalkMap v)).commRingCatIsoToRingEquiv
  exact E.injective.isDomain E.toRingHom

/-- A smooth point of the given actual nodal-curve presentation has an
integral original stalk. -/
theorem actualSmoothAt_stalk_isDomain {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (x : X) (h : SmoothAt q x) :
    IsDomain (X.presheaf.stalk x) := by
  obtain ⟨U, j, hj, u, hu, hs⟩ := h
  let : IsOpenImmersion j := hj
  let : SmoothOfRelativeDimension 1 (j ≫ q) := hs
  let : IsDomain (U.presheaf.stalk u) := actualSmoothCurve_stalk_isDomain (j ≫ q) u
  rw [← hu]
  let E := (asIso (j.stalkMap u)).commRingCatIsoToRingEquiv
  exact E.injective.isDomain E.toRingHom

end WP.AlgebraicGeometry.MarkedCurves
