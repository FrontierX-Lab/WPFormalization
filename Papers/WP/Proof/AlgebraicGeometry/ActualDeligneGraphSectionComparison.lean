import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphMovingSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphSlide

/-! Naturality before choosing a specific graph section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "P" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "omegaBase" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase

variable {g n : ℕ}
    {B : Type} [CommRing B] (C : StableMarkedCurveFamily (pt B) g n) [Smooth C.prestable.projection]
    {R : Type} [CommRing R] (b : pt R ⟶ pt B)
    (s : pt R ⟶ (cartesianStableFamily C b).prestable.curve)
    (hs : s ≫ pullback.snd C.prestable.projection b = 𝟙 _)

local notation "Y" => cartesianStableFamily C b
local notation "r" => pullback.fst C.prestable.projection b
local notation "p" => pullback.snd C.prestable.projection b

open WP.Geometry.SectionConormal.Comparison


variable (z : pt ℂ ⟶ pt B)
local notation "Z" => cartesianStableFamily C z
local notation "d" => pullback.fst C.prestable.projection z
local notation "q" => pullback.snd C.prestable.projection z

set_option maxHeartbeats 185000 in
-- Treat the target location as an independent morphism to avoid reducing the diagonal.
theorem section_square (c : pt R ⟶ C.prestable.curve) (h : s ≫ r = c)
    (x : pt ℂ ⟶ pt R)
    (l : (Z).prestable.curve ⟶ (Y).prestable.curve)
    (v : pt ℂ ⟶ (Z).prestable.curve) (hv : v ≫ q = 𝟙 _)
    (hl : l ≫ r = d) (hp : l ≫ p = q ≫ x) (he : v ≫ l = x ≫ s)
    (e : x ≫ c = v ≫ d) :
    conormalMap s v l x he ≫ (movingAdjunction C z v hv).hom =
      (P x).map (movingAdjunction C b s hs ≪≫
        (Scheme.Modules.pullbackCongr h).app (K C)).hom ≫
        (Scheme.Modules.pullbackComp x c).hom.app (K C) ≫
        (Scheme.Modules.pullbackCongr e).hom.app (K C) := by
  have e' : x ≫ s ≫ r = v ≫ d := (congrArg (x ≫ ·) h).trans e
  exact (moving_square C b s hs z x l v hv hl hp he e').trans
    (slide x h e' e (K C) (movingAdjunction C b s hs))

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
