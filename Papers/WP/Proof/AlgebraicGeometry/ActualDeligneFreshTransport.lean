import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshTwist
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicComposition

/-! Functoriality of adding a Cartier pole for actual pullback comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Fresh

variable {S T : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (G : StableMarkedCurveFamily T g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))

local notation "I" => actualStableMarkingIdealModule
local notation "L" => actualStableMarkedLogarithmicTwist

theorem retained_commutes
    (v : G.prestable.curve ⟶ F.prestable.curve)
    (a : (Scheme.Modules.pullback v).obj (I F) ⟶ I G)
    (b : (Scheme.Modules.pullback v).obj (I (old F h)) ⟶ I (old G k))
    (ha : a ≫ inclusion (full G) = (Scheme.Modules.pullback v).map (inclusion (full F)) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso v).hom)
    (hb : b ≫ inclusion (retained G k) =
      (Scheme.Modules.pullback v).map (inclusion (retained F h)) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso v).hom) :
    (Scheme.Modules.pullback v).map (retainedMap F h) ≫ b = a ≫ retainedMap G k := by
  apply (cancel_mono (inclusion (retained G k))).mp
  rw [Category.assoc, Category.assoc, hb, ← Category.assoc, ← Functor.map_comp]
  have h₁ : retainedMap F h ≫ inclusion (retained F h) = inclusion (full F) :=
    Divisor.mapIdeal_inclusion (retained_le F h)
  have h₂ : retainedMap G k ≫ inclusion (retained G k) = inclusion (full G) :=
    Divisor.mapIdeal_inclusion (retained_le G k)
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
    (b : (Scheme.Modules.pullback v).obj (I (old F h)) ≅ I (old G k))
    (e : (Scheme.Modules.pullback v).obj M ≅ N)
    (hf : (Scheme.Modules.pullback v).map (retainedMap F h) ≫ b.hom =
      a.hom ≫ retainedMap G k) :
    (Scheme.Modules.pullback v).map (add F h M) ≫ transport v a e =
      transport v b e ≫ add G k N := by
  unfold transport
  rw [← Category.assoc, add_compare, Category.assoc, Category.assoc, intertwine _ _ a b e hf]
  rfl

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
