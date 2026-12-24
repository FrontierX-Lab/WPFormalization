import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularGraph
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularMovingNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphMovingSquare

/-! Specialization to a smooth fibre by way of a relatively smooth open. -/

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
    {B : Type} [CommRing B] (C : StableMarkedCurveFamily (pt B) g n)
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

set_option maxHeartbeats 1700000 in
-- Compare the canonical atlases on both actual base changes.
theorem regular_moving_square [Smooth (Z).prestable.projection]
    (M : SmoothSectionNeighbourhood (Y).prestable.projection s)
    (x : pt ℂ ⟶ pt R)
    (l : (Z).prestable.curve ⟶ (Y).prestable.curve)
    (v : pt ℂ ⟶ (Z).prestable.curve) (hv : v ≫ q = 𝟙 _)
    (hl : l ≫ r = d) (hp : l ≫ p = q ≫ x) (he : v ≫ l = x ≫ s)
    {W : C.prestable.curve.Opens} [Smooth (W.ι ≫ C.prestable.projection)]
    (hW : ∀ y, (v ≫ d) y ∈ W)
    (e : x ≫ s ≫ r = v ≫ d) :
    conormalMap s v l x he ≫ (movingFibre C z v hv).hom =
      (P x).map (regularMoving C b s hs M).hom ≫
        ((Scheme.Modules.pullbackComp x (s ≫ r)).app (K C)).hom ≫
        ((Scheme.Modules.pullbackCongr e).app (K C)).hom := by
  let _ := separated C
  let _ := separated Y
  let _ := separated Z
  let _ : IsClosedImmersion s := Graph.mark_closed (regularSection Y s hs M) 0
  let _ : IsAffineHom r := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom b)
  let _ : IsAffineHom d := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom z)
  exact Graph.regular_moving_natural s r l x v d (atlas C) (atlas Z)
    (pointAdjunction Z v hv) (point_along Z v hv) (omegaBase C z)
    (Graph.base_preserves C z) (atlas Y) (regularPointAdjunction Y s hs M)
    (regular_point_along Y s hs M) (omegaBase C b) (Graph.base_preserves C b)
    hW hs hl hp he e

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
