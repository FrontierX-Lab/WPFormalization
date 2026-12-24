import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshTransport

/-! Converting the two marking and canonical coefficient identities into a commuting square. -/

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

theorem add_square
    (M : F.prestable.curve.Modules) (N : G.prestable.curve.Modules)
    (v : G.prestable.curve ⟶ F.prestable.curve)
    (a : (Scheme.Modules.pullback v).obj (I F) ≅ I G)
    (b : (Scheme.Modules.pullback v).obj (I (old F h)) ≅ I (old G k))
    (e e' : (Scheme.Modules.pullback v).obj M ≅ N)
    (p : (Scheme.Modules.pullback v).obj (L F M) ⟶ L G N)
    (q : (Scheme.Modules.pullback v).obj (L (old F h) M) ⟶ L (old G k) N)
    (ha : a.hom ≫ inclusion (full G) = (Scheme.Modules.pullback v).map (inclusion (full F)) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso v).hom)
    (hb : b.hom ≫ inclusion (retained G k) =
      (Scheme.Modules.pullback v).map (inclusion (retained F h)) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso v).hom)
    (he : e' = e) (hp : p = transport v a e) (hq : q = transport v b e') :
    (Scheme.Modules.pullback v).map (add F h M) ≫ p = q ≫ add G k N := by
  rw [hp,hq,he]
  exact add_transport F h G k M N v a b e (retained_commutes F h G k v _ _ ha hb)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
