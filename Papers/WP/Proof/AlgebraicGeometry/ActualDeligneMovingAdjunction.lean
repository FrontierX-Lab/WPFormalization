import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointAdjunction

/-! Adjunction on moving graphs over a general affine family. -/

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

def movingAdjunction : conormal s ≅ (P (s ≫ r)).obj (K C) := by
  let _ : Smooth (Y).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection b))
  exact pointAdjunction Y s hs ≪≫ (P s).mapIso (omegaBase C b).symm ≪≫
    (Scheme.Modules.pullbackComp s r).app (K C)

def graphPoint (a : pt R ⟶ C.prestable.curve) :
    pt R ⟶ pullback C.prestable.projection (a ≫ C.prestable.projection) :=
  pullback.lift a (𝟙 _) (Category.id_comp _).symm

omit [Smooth C.prestable.projection] in
theorem graph_fst (a : pt R ⟶ C.prestable.curve) :
    graphPoint C a ≫ pullback.fst C.prestable.projection (a ≫ C.prestable.projection) = a :=
  pullback.lift_fst _ _ _

omit [Smooth C.prestable.projection] in
theorem graph_snd (a : pt R ⟶ C.prestable.curve) :
    graphPoint C a ≫ pullback.snd C.prestable.projection (a ≫ C.prestable.projection) = 𝟙 _ :=
  pullback.lift_snd _ _ _

def diagonalAdjunction (a : pt R ⟶ C.prestable.curve) :
    conormal (graphPoint C a) ≅ (P a).obj (K C) :=
  movingAdjunction C _ _ (graph_snd C a) ≪≫
    (Scheme.Modules.pullbackCongr (graph_fst C a)).app (K C)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
