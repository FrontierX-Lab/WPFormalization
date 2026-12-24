import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphMovingNatural

/-! Functorial expression for the conormal comparison after a base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "P" => Scheme.Modules.pullback
local notation "δ" => actualValuationAtlasDerivative
open Adjunction Sections WP.Geometry.SectionConormal.Comparison
open Opposite KaehlerDifferential

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
variable {S : Type} [CommRing S] {Z : Scheme.{0}}
    {p : Y ⟶ pt R} {q : Z ⟶ pt S}
    (s : pt R ⟶ Y) (r : Y ⟶ X) (l : Z ⟶ Y) (x : pt S ⟶ pt R) (v : pt S ⟶ Z)
    (d : Z ⟶ X)
    {U : X.Opens} {V : Z.Opens} {W : Y.Opens} {T : (pt R).Opens}

variable {B : Type} [CommRing B] {π₀ : X ⟶ pt B}

open WP.Geometry.ModuleHomSheaf.Pullback
local notation "L" => actualCanonicalModuleAtlasLine

variable [X.IsSeparated] [Z.IsSeparated]
    (F : ∀ z : X, ActualRelativeCanonicalModuleFrame π₀ z)
    (H : ∀ z : Z, ActualRelativeCanonicalModuleFrame q z)
    (u : conormal v ≅ (P v).obj (L H)) (hu : Along H v u.hom)
    (a : (P d).obj (L F) ≅ L H) (ha : Preserves F H d a.hom)

variable [Y.IsSeparated]
    (G : ∀ z : Y, ActualRelativeCanonicalModuleFrame p z)
    (u' : conormal s ≅ (P s).obj (L G)) (hu' : Along G s u'.hom)
    (a' : (P r).obj (L F) ≅ L G) (ha' : Preserves F G r a'.hom)

include hu ha hu' ha' in
theorem moving_functor [Smooth π₀] [IsAffineHom d] [IsAffineHom r]
    [IsClosedImmersion s] [Subsingleton ↥(pt S)]
    (hs : s ≫ p = 𝟙 _) (hl : l ≫ r = d) (hp : l ≫ p = q ≫ x)
    (he : v ≫ l = x ≫ s) (e : x ≫ s ≫ r = v ≫ d) :
    conormalMap s v l x he ≫ (direct v d F H u a).hom =
      (P x).map (direct s r F G u' a').hom ≫
        (Scheme.Modules.pullbackComp x (s ≫ r)).hom.app (L F) ≫
        (Scheme.Modules.pullbackCongr e).hom.app (L F) := by
  exact moving_natural s r l x v d F H u hu a ha G u' hu' a' ha' hs hl hp he e

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
