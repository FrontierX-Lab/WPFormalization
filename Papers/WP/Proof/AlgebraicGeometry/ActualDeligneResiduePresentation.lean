import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCotangentTransport

/-! The residue is the scalar of the endomorphism induced on the marked cotangent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.SectionConormal
open WP.Geometry.SectionConormal.Comparison Sections

namespace Fresh

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "I" => actualStableMarkingIdealModule
local notation "d" => Adjunction.marked
local notation "s₀" => Adjunction.scalarEnd
local notation "i" => Fin.last n

private theorem cancel_middle {X Y : Scheme.{0}} (f : Y ⟶ X)
    {A B : X.Modules} {M N : Y.Modules}
    (u : (Scheme.Modules.pullback f).obj A ≅ M)
    (v : (Scheme.Modules.pullback f).obj B ≅ N)
    (w : M ≅ (Scheme.Modules.pullback f).obj B) (e : homSheaf Y M M ≅ unit Y) :
    (comparison f A B ≫ (homIso Y u v).hom) ≫
        (homIso Y (Iso.refl M) (w ≪≫ v).symm).hom ≫ e.hom =
      transport f u w.symm ≫ e.hom := by
  rw [Category.assoc, ← Category.assoc (homIso Y u v).hom, homIso_comp_hom,
    Iso.trans_refl, show (w ≪≫ v).symm = v.symm ≪≫ w.symm from rfl,
    Iso.self_symm_id_assoc, transport, Category.assoc]

theorem residue_presentation :
    (residueUnit F h).hom =
      transport (last F) (cotangent F h) (d F i).symm ≫ (s₀ F i).hom := by
  let _ := last_pole_free F h (K F)
  let v := asIso ((Scheme.Modules.pullback (last F)).map
    (actualStableMarkedLogarithmicTwist_inclusion (old F h) (K F)))
  exact cancel_middle (last F) (cotangent F h) v (d F i) (s₀ F i)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
