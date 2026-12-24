import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphMovingFunctor
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMovingAdjunction
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphScalar

/-! Specialization of the adjunction for sections of a genuinely varying family. -/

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



theorem moving_eq_direct :
    letI := separated C
    letI := separated Y
    letI : Smooth (Y).prestable.projection := inferInstanceAs (Smooth p)
    Graph.direct s r (atlas C) (atlas Y) (pointAdjunction Y s hs) (omegaBase C b) =
      movingAdjunction C b s hs := by
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
