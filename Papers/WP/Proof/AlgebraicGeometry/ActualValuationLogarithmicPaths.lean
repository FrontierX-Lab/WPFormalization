import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections

/-! Two pullback paths of marked logarithmic lines to one test point,
one on the original family and one through a marked isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic

variable {V K L : Type} [CommRing V] [CommRing K] [CommRing L]
    {g n : ℕ} (F G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)
    (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of V))
    (a : cartesianStableFamily F t ≅ cartesianStableFamily G t)
    (s : Spec (CommRingCat.of L) ⟶ (cartesianStableFamily G t).prestable.curve)

local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "lineOver" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase

/-- The line in which the two coefficients are compared. -/
abbrev N := (Scheme.Modules.pullback s).obj (line (cartesianStableFamily G t))

/-- The original point of the source family. -/
abbrev sourcePoint := s ≫ pullback.fst G.prestable.projection t

/-- The original point of the target family. -/
abbrev targetPoint := (s ≫ a.inv.iso.hom) ≫ pullback.fst F.prestable.projection t

/-- Direct pullback of the original source logarithmic line. -/
def bg : (Scheme.Modules.pullback (sourcePoint G t s)).obj (line G) ≅ N G t s :=
  ((Scheme.Modules.pullbackComp s (pullback.fst G.prestable.projection t)).app (line G)).symm ≪≫
    (Scheme.Modules.pullback s).mapIso (lineOver G t) ≪≫ Iso.refl (N G t s)

/-- Identification of the two lines on the changed ground through the marked isomorphism. -/
def beta : (Scheme.Modules.pullback (s ≫ a.inv.iso.hom)).obj
    (line (cartesianStableFamily F t)) ≅ N G t s :=
  ((Scheme.Modules.pullbackComp s a.inv.iso.hom).app
    (line (cartesianStableFamily F t))).symm ≪≫
    (Scheme.Modules.pullback s).mapIso
      (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
        (F := cartesianStableFamily F t) (H := cartesianStableFamily G t) a.inv) ≪≫
          Iso.refl (N G t s)

/-- Pullback of the original target logarithmic line through the marked isomorphism. -/
def bf : (Scheme.Modules.pullback (targetPoint F G t a s)).obj (line F) ≅ N G t s :=
  ((Scheme.Modules.pullbackComp (s ≫ a.inv.iso.hom)
    (pullback.fst F.prestable.projection t)).app (line F)).symm ≪≫
    (Scheme.Modules.pullback (s ≫ a.inv.iso.hom)).mapIso (lineOver F t) ≪≫ beta F G t a s

end WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic
