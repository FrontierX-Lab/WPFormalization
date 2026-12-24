import Papers.WP.Proof.External.Classical.ActualDoubleDualOfInverseLine

/-! A locally principal cut remains locally principal under arbitrary base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {T Y : Scheme.{0}}

/-- A generator on an affine subscheme gives an actual local generator
in the original scheme on that same affine open. -/
theorem affine_generator_at (I : T.IdealSheafData) (U : T.affineOpens) (x : T) (hx : x ∈ U.val)
    (r : Γ(U.val.toScheme, ⊤))
    (hr : (I.comap U.val.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r}) :
    ∃ (V : T.affineOpens) (s : Γ(T, V.val)), x ∈ V.val ∧ I.ideal V = Ideal.span {s} := by
  let j := U.val.ι
  let H : U.val.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let V : T.affineOpens := ⟨j ''ᵁ H, H.property.image_of_isOpenImmersion j⟩
  have hv : V = U := Subtype.ext (j.image_top_eq_opensRange.trans U.val.opensRange_ι)
  let e := (j.appIso H.val).symm.commRingCatIsoToRingEquiv
  refine ⟨V, e r, hv.symm ▸ hx, ?_⟩
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hr
  change (I.ideal V).comap e.toRingHom = Ideal.span {r} at hr
  rw [← Ideal.map_comap_of_surjective e.toRingHom e.surjective (I.ideal V), hr,
    Ideal.map_span, Set.image_singleton]
  rfl

/-- The pullback of the ideal equation is locally principal even before regularity. -/
theorem principal_comap_of_cartier {v : Y ⟶ W} (hv : CartierEquations v) (a : T ⟶ W)
    (x : T) : ∃ (V : T.affineOpens) (s : Γ(T, V.val)), x ∈ V.val ∧
      (v.ker.comap a).ideal V = Ideal.span {s} := by
  obtain ⟨U, t, ht, he, hr⟩ := hv (a x)
  obtain ⟨r, h, _⟩ := actualCartierEquation_on_open v.ker U t he hr
  obtain ⟨V, hV, hx, hy⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ a ⁻¹ᵁ U.val from ht)
  let _ : IsAffine V.toScheme := hV
  let _ : IsAffine U.val.toScheme := U.property
  let f := a.resLE U.val V hy
  have e := affinePrincipalIdeal_comap_top f (v.ker.comap U.val.ι) r h
  have hw : f ≫ U.val.ι = V.ι ≫ a := a.resLE_comp_ι hy
  rw [← Scheme.IdealSheafData.comap_comp, hw, Scheme.IdealSheafData.comap_comp] at e
  exact affine_generator_at (v.ker.comap a) ⟨V, hV⟩ x hx (f.appTop r) e

end WP.NefFoundations
