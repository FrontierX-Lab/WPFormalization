import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedAffineGeneratorScale

/-! The comparison coefficient can be read by testing both frames on a common line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open ComplexEtale
local notation "T" => Spec (CommRingCat.of ℂ)

theorem point_ratio {M N : (T).Modules} (r s : unit (T) ≅ M) (p : unit (T) ≅ N)
    (f : (Scheme.Modules.pullback (𝟙 (T))).obj M ⟶ N) (u : ℂˣ)
    (hr : sectionImage (𝟙 (T)) r.hom ≫ f =
      Scalars.multiply (T) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv u.val) ≫ p.hom)
    (hs : sectionImage (𝟙 (T)) s.hom ≫ f = p.hom) :
    complexPointEval (𝟙 (T)) (unitIsoCoefficient (r ≪≫ s.symm)).val = u.val := by
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  let v := Units.map e.inv.hom.toMonoidHom u
  let z := Scalars.multiplyIso (T) v
  have h := unit_pull (𝟙 (T)) r s (z ≪≫ p) p f hr hs
  rw [Scheme.Hom.id_appTop, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at h
  change (unitIsoCoefficient (r ≪≫ s.symm)).val =
    unitCoefficient (Scalars.multiply (T) (e.inv u.val)) at h
  rw [scalar_coefficient] at h
  rw [h]
  unfold complexPointEval
  rw [Scheme.Hom.id_appTop, Category.id_comp]
  exact ConcreteCategory.congr_hom e.inv_hom_id u.val

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
