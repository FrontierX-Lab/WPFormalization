import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneZeroFibre

/-! Express specialization by the logarithmic line isomorphism over the direct point map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology WP.Geometry.GroundSections
open Filter
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing

open ArbitraryLogarithmic ComplexEtale
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {R T : Type} [CommRing R] [CommRing T] {g n d : ℕ}
    {S : Scheme.{0}} (U : StableMarkedCurveFamily S g n)
    (p : pt R ⟶ S) (z : pt T ⟶ pt R)

local notation "G" => cartesianStableFamily U p
local notation "H₀" => cartesianStableFamily U (z ≫ p)
local notation "J" => cartesianStableFamily (G) z
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase

def directLine : (Scheme.Modules.pullback (pointMap U p z)).obj (L G) ≅ L H₀ :=
  let a := (direct U p z).hom.iso.hom
  let b := pullback.fst (G).prestable.projection z
  ((Scheme.Modules.pullbackComp a b).app (L G)).symm ≪≫
    (Scheme.Modules.pullback a).mapIso
      (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase G z) ≪≫
    actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := J) (H := H₀)
      (direct U p z).hom

theorem specialize_direct :
    Symbol.specialize U p z =
      actualRankOneSectionRing_pullbackToFrames (charts G) (A G).frame (pointMap U p z)
        (directLine U p z) (A G).covers (charts H₀) (A H₀).frame (A H₀).covers := by
  exact actualRankOneSectionRing_pullbackToFrames_comp (charts G) (A G).frame
    (pullback.fst (G).prestable.projection z)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase G z)
    (A G).covers (charts J) (A J).frame (A J).covers (direct U p z).hom.iso.hom
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := J) (H := H₀)
      (direct U p z).hom) (charts H₀) (A H₀).frame (A H₀).covers

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
