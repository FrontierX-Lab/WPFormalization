import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularSection

/-! Specialization of a graph in the smooth locus to a smooth geometric fibre. -/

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
    {R : Type} [CommRing R]
    (a : pt R ⟶ C.prestable.curve)
local notation "b" => a ≫ C.prestable.projection
local notation "s" => graphPoint C a
local notation "Y" => cartesianStableFamily C b
local notation "r" => pullback.fst C.prestable.projection b
local notation "p" => pullback.snd C.prestable.projection b

open WP.Geometry.SectionConormal.Comparison

variable (z : pt ℂ ⟶ pt B)
local notation "Z" => cartesianStableFamily C z
local notation "d" => pullback.fst C.prestable.projection z
local notation "q" => pullback.snd C.prestable.projection z

set_option maxHeartbeats 185000 in
-- Restrict both canonical atlases to the same diagonal and compare the two section maps.
theorem regular_graph_diagonal [Smooth (Z).prestable.projection]
    {W : C.prestable.curve.Opens} [Smooth (W.ι ≫ C.prestable.projection)]
    (hW : ∀ y, a y ∈ W) (x : pt ℂ ⟶ pt R)
    (l : (Z).prestable.curve ⟶ (Y).prestable.curve)
    (v : pt ℂ ⟶ (Z).prestable.curve) (hv : v ≫ q = 𝟙 _)
    (hl : l ≫ r = d) (hp : l ≫ p = q ≫ x) (he : v ≫ l = x ≫ s)
    (e : x ≫ a = v ≫ d) :
    conormalMap s v l x he ≫ (movingFibre C z v hv).hom =
      (P x).map (regularDiagonal C a hW).hom ≫
        (Scheme.Modules.pullbackComp x a).hom.app (K C) ≫
        (Scheme.Modules.pullbackCongr e).hom.app (K C) := by
  exact regular_section_square C b s (graph_snd C a) z (regularGraph C a hW) a
    (graph_fst C a) x l v hv hl hp he hW e

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
