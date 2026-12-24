import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshResidueUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualLogarithmicInclusionCoefficient

/-! Factorization of the actual canonical inclusion over the retained divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Fresh

variable {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

private theorem compose {X : Scheme.{0}} {I J M : X.Modules}
    (a : I ⟶ unit X) (b : J ⟶ I) :
    mapHom X (unit X) M a (𝟙 M) ≫ mapHom X I M b (𝟙 M) =
      mapHom X (unit X) M (b ≫ a) (𝟙 M) := by
  ext U φ
  let G := SheafOfModules.overFunctor X.ringCatSheaf U
  change G.map b ≫ (G.map a ≫ φ ≫ G.map (𝟙 M)) ≫ G.map (𝟙 M) =
    G.map (b ≫ a) ≫ φ ≫ G.map (𝟙 M)
  rw [G.map_id, G.map_comp, Category.comp_id, Category.comp_id, Category.assoc]

theorem inclusion_add (M : F.prestable.curve.Modules) :
    actualStableMarkedLogarithmicTwist_inclusion (old F h) M ≫ add F h M =
      actualStableMarkedLogarithmicTwist_inclusion F M := by
  let u := inclusion (retained F h)
  have he : retainedMap F h ≫ u = inclusion (full F) :=
    Divisor.mapIdeal_inclusion (retained_le F h)
  change ((homUnitIso F.prestable.curve M).inv ≫
    mapHom F.prestable.curve _ M u (𝟙 M)) ≫
    mapHom F.prestable.curve _ M (retainedMap F h) (𝟙 M) = _
  rw [Category.assoc, compose, he]
  rfl

theorem equation (V : F.prestable.curve.affineOpens)
    (s t : Γ(F.prestable.curve, V.val))
    (hs : (previous F h).ideal V = Ideal.span {s})
    (ht : (last F).ker.ideal V = Ideal.span {t}) :
    (actualStableMarkingDivisorIdeal F).ideal V = Ideal.span {s * t} := by
  rw [sum_divisor F h, ideal_mul, Pi.mul_apply, hs, ht, Ideal.span_singleton_mul_span_singleton]

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
