import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueTransportSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFamilyTransport

/-! The residue of the actual logarithmic twist at the fresh mark respects transport. -/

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

theorem residue_natural (f : G.prestable.curve ⟶ F.prestable.curve)
    (t : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R)) (e : last G ≫ f = t ≫ last F)
    (a : (Scheme.Modules.pullback f).obj (I F) ≅ I G)
    (b : (Scheme.Modules.pullback f).obj (K F) ≅ K G)
    (c : (Scheme.Modules.pullback f).obj (L F) ≅ L G)
    (ha : a.hom ≫ inclusion (full G) = (Scheme.Modules.pullback f).map (inclusion (full F)) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso f).hom)
    (hb : conormalMap (last F) (last G) f t e ≫ (d G i).hom =
      (Scheme.Modules.pullback t).map (d F i).hom ≫ induced (last F) (last G) f t e b.hom)
    (hc : c.hom = transport f a b) :
    induced (last F) (last G) f t e c.hom ≫ (residueUnit G k).hom =
      (Scheme.Modules.pullback t).map (residueUnit F h).hom ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso t).hom := by
  rw [residue_presentation, residue_presentation, hc]
  exact residue_square (last F) (last G) f t e a b (cotangent F h) (cotangent G k)
    (d F i) (d G i) (conormalMap (last F) (last G) f t e)
    (cotangent_transport F h G k f t e a ha) hb (s₀ F i) (s₀ G i) rfl rfl

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
