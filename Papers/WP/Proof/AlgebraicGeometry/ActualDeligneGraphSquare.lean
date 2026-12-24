import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphScalar

/-! The graph adjunction specializes to ordinary adjunction at the chosen point. -/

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

open WP.Geometry.SectionConormal.Comparison

set_option maxHeartbeats 1500000 in
-- Specialize the graph calculation to the canonical line of an actual smooth marked family.
theorem graph_square (x : pt ℂ ⟶ pt R)
    (l : C.prestable.curve ⟶ (Y).prestable.curve)
    (t : pt ℂ ⟶ C.prestable.curve) (ht : t ≫ C.prestable.projection = 𝟙 _)
    (hl : l ≫ r = 𝟙 _) (hp : l ≫ p = C.prestable.projection ≫ x) (he : t ≫ l = x ≫ s) :
    conormalMap s t l x he ≫ (pointAdjunction C t ht).hom =
      (P x).map (graphAdjunction C b s hs).hom ≫
        ((Scheme.Modules.pullbackComp x (s ≫ r)).app (K C)).hom ≫
        ((Scheme.Modules.pullbackCongr (show x ≫ s ≫ r = t by
          rw [← Category.assoc,← he,Category.assoc,hl,Category.comp_id])).app (K C)).hom := by
  let _ := separated C
  let _ := separated Y
  let _ : Smooth (Y).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection b))
  let _ : (actualCanonicalModuleAtlasLine (atlas C)).IsLocallyFree :=
    actualCanonicalModuleAtlasLine_locallyFree (atlas C)
  let _ : IsClosedImmersion t := Graph.mark_closed (singleSection C t ht) 0
  let _ : IsClosedImmersion s := Graph.mark_closed (singleSection Y s hs) 0
  let _ : IsAffineHom r := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom b)
  have e : x ≫ s ≫ r = t := by
    rw [← Category.assoc,← he,Category.assoc,hl,Category.comp_id]
  exact Graph.natural_graph s r l x t (atlas C) (atlas Y) (pointAdjunction Y s hs)
    (point_along Y s hs) (pointAdjunction C t ht) (point_along C t ht) (omegaBase C b)
    (Graph.base_preserves C b) hs ht hl hp he e

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
