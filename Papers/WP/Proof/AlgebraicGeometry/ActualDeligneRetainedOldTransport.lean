import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationReadSection
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshTransport

/-! Compatibility of the old logarithmic inclusion with pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open Scheme.IdealSheafData WP.Geometry.SectionConormal.Comparison

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation
open ArbitraryLogarithmic

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (j : Fin (n + 1))
    (F : StableMarkedCurveFamily (pt R) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (Relative.retained F j))
    (G : StableMarkedCurveFamily (pt D) g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (Relative.retained G j))

local notation "I" => actualStableMarkingIdealModule
local notation "L" => actualStableMarkedLogarithmicTwist

theorem add_compare (M : F.prestable.curve.Modules) {Y : Scheme.{0}} (f : Y ⟶ F.prestable.curve) :
    (Scheme.Modules.pullback f).map (addAt F j h M) ≫
      comparison f (actualStableMarkingIdealModule F) M =
    comparison f (actualStableMarkingIdealModule (kept F j h)) M ≫
      mapHom Y _ _ ((Scheme.Modules.pullback f).map (oldIdeal F j h)) (𝟙 _) := by
  rw [addAt, comparison_naturality, (Scheme.Modules.pullback f).map_id]

theorem retained_commutes
    (v : G.prestable.curve ⟶ F.prestable.curve)
    (a : (Scheme.Modules.pullback v).obj (I F) ⟶ I G)
    (b : (Scheme.Modules.pullback v).obj (I (kept F j h)) ⟶ I (kept G j k))
    (ha : a ≫ inclusion (Fresh.full G) =
      (Scheme.Modules.pullback v).map (inclusion (Fresh.full F)) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso v).hom)
    (hb : b ≫ inclusion (oldSub G j) =
      (Scheme.Modules.pullback v).map (inclusion (oldSub F j)) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso v).hom) :
    (Scheme.Modules.pullback v).map (oldIdeal F j h) ≫ b = a ≫ oldIdeal G j k := by
  apply (cancel_mono (inclusion (oldSub G j))).mp
  rw [Category.assoc, Category.assoc, hb, ← Category.assoc, ← Functor.map_comp]
  have h₁ : oldIdeal F j h ≫ inclusion (oldSub F j) = inclusion (Fresh.full F) :=
    Divisor.mapIdeal_inclusion (previous_le F j)
  have h₂ : oldIdeal G j k ≫ inclusion (oldSub G j) = inclusion (Fresh.full G) :=
    Divisor.mapIdeal_inclusion (previous_le G j)
  rw [h₁,h₂,ha]

private theorem intertwine {X : Scheme.{0}} {A B M C D N : X.Modules}
    (f : A ⟶ B) (g : C ⟶ D) (a : A ≅ C) (b : B ≅ D) (e : M ≅ N)
    (hf : f ≫ b.hom = a.hom ≫ g) :
    mapHom X _ M f (𝟙 M) ≫ (homIso X a e).hom =
      (homIso X b e).hom ≫ mapHom X _ N g (𝟙 N) := by
  have he : a.inv ≫ f = g ≫ b.inv := by
    rw [← cancel_mono b.hom, Category.assoc, hf, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  ext U φ
  let E := SheafOfModules.overFunctor X.ringCatSheaf U
  change E.map a.inv ≫ (E.map f ≫ φ ≫ E.map (𝟙 M)) ≫ E.map e.hom =
    E.map g ≫ (E.map b.inv ≫ φ ≫ E.map e.hom) ≫ E.map (𝟙 N)
  simp only [E.map_id, Category.comp_id, Category.assoc]
  rw [← Category.assoc, ← Category.assoc (E.map g), ← E.map_comp, ← E.map_comp, he]
  rw [Category.id_comp]

theorem add_transport
    (M : F.prestable.curve.Modules) (N : G.prestable.curve.Modules)
    (v : G.prestable.curve ⟶ F.prestable.curve)
    (a : (Scheme.Modules.pullback v).obj (I F) ≅ I G)
    (b : (Scheme.Modules.pullback v).obj (I (kept F j h)) ≅ I (kept G j k))
    (e : (Scheme.Modules.pullback v).obj M ≅ N)
    (hf : (Scheme.Modules.pullback v).map (oldIdeal F j h) ≫ b.hom =
      a.hom ≫ oldIdeal G j k) :
    (Scheme.Modules.pullback v).map (addAt F j h M) ≫ transport v a e =
      transport v b e ≫ addAt G j k N := by
  unfold transport
  rw [← Category.assoc, add_compare, Category.assoc, Category.assoc, intertwine _ _ a b e hf]
  rfl


theorem add_square
    (M : F.prestable.curve.Modules) (N : G.prestable.curve.Modules)
    (v : G.prestable.curve ⟶ F.prestable.curve)
    (a : (Scheme.Modules.pullback v).obj (I F) ≅ I G)
    (b : (Scheme.Modules.pullback v).obj (I (kept F j h)) ≅ I (kept G j k))
    (e e' : (Scheme.Modules.pullback v).obj M ≅ N)
    (p : (Scheme.Modules.pullback v).obj (L F M) ⟶ L G N)
    (q : (Scheme.Modules.pullback v).obj (L (kept F j h) M) ⟶ L (kept G j k) N)
    (ha : a.hom ≫ inclusion (Fresh.full G) =
      (Scheme.Modules.pullback v).map (inclusion (Fresh.full F)) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso v).hom)
    (hb : b.hom ≫ inclusion (oldSub G j) =
      (Scheme.Modules.pullback v).map (inclusion (oldSub F j)) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso v).hom)
    (he : e' = e) (hp : p = transport v a e) (hq : q = transport v b e') :
    (Scheme.Modules.pullback v).map (addAt F j h M) ≫ p = q ≫ addAt G j k N := by
  rw [hp,hq,he]
  exact add_transport j F h G k M N v a b e (retained_commutes j F h G k v _ _ ha hb)

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
