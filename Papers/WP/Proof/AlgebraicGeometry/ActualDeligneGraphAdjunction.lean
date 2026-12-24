import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointAdjunction

/-! Adjunction on the graph of an arbitrary section of a constant smooth curve. -/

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
    (C : StableMarkedCurveFamily (pt ℂ) g n) [Smooth C.prestable.projection]
    {R : Type} [CommRing R] (b : pt R ⟶ pt ℂ)
    (s : pt R ⟶ (cartesianStableFamily C b).prestable.curve)
    (hs : s ≫ pullback.snd C.prestable.projection b = 𝟙 _)

local notation "Y" => cartesianStableFamily C b
local notation "r" => pullback.fst C.prestable.projection b
local notation "p" => pullback.snd C.prestable.projection b

def graphAdjunction : conormal s ≅ (P (s ≫ r)).obj (K C) := by
  let _ : Smooth (Y).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection b))
  exact pointAdjunction Y s hs ≪≫ (P s).mapIso (omegaBase C b).symm ≪≫
    (Scheme.Modules.pullbackComp s r).app (K C)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
