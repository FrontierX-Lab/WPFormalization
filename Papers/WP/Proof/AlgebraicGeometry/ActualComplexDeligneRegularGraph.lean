import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularAdjunction
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFibreCover

/-! Adjunction in a smooth open of an arbitrary family, and along graphs in that open. -/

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

def movingFibre [Smooth (Y).prestable.projection] : conormal s ≅ (P (s ≫ r)).obj (K C) :=
  pointAdjunction Y s hs ≪≫ (P s).mapIso (omegaBase C b).symm ≪≫
    (Scheme.Modules.pullbackComp s r).app (K C)

def regularMoving (M : SmoothSectionNeighbourhood (Y).prestable.projection s) :
    conormal s ≅ (P (s ≫ r)).obj (K C) :=
  regularPointAdjunction Y s hs M ≪≫ (P s).mapIso (omegaBase C b).symm ≪≫
    (Scheme.Modules.pullbackComp s r).app (K C)

open SepTree.Cutting

variable (a : pt R ⟶ C.prestable.curve)
    {W : C.prestable.curve.Opens} [Smooth (W.ι ≫ C.prestable.projection)]
    (hW : ∀ y, a y ∈ W)

local notation "b₁" => a ≫ C.prestable.projection

def regularGraph : SmoothSectionNeighbourhood
    (cartesianStableFamily C b₁).prestable.projection (graphPoint C a) := by
  let q := C.prestable.projection
  let j := fibreMap («r» := q) b₁ W.ι rfl
  have h : Set.range a ⊆ Set.range W.ι := by
    rw [W.range_ι]
    rintro _ ⟨y, rfl⟩
    exact hW y
  let l := IsOpenImmersion.lift W.ι a h
  have hl : l ≫ W.ι = a := IsOpenImmersion.lift_fac _ _ _
  have he : l ≫ W.ι ≫ q = 𝟙 _ ≫ b₁ := by rw [← Category.assoc, hl, Category.id_comp]
  let u := pullback.lift l (𝟙 _) he
  let _ : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (fibreMap_pullback («r» := q) b₁ W.ι rfl).flip
      (inferInstance : IsOpenImmersion W.ι)
  refine { U := _, j := j, sectionLift := u, factor := ?_, smooth := ?_ }
  · apply pullback.hom_ext
    · unfold j u
      rw [Category.assoc, fibreMap_fst, ← Category.assoc, pullback.lift_fst, hl, graph_fst]
    unfold j u
    rw [Category.assoc, fibreMap_snd, pullback.lift_snd, graph_snd]
  · change Smooth (j ≫ pullback.snd q b₁)
    unfold j
    rw [fibreMap_snd]
    infer_instance

def regularDiagonal : conormal (graphPoint C a) ≅ (P a).obj (K C) :=
  regularMoving C _ _ (graph_snd C a) (regularGraph C a hW) ≪≫
    (Scheme.Modules.pullbackCongr (graph_fst C a)).app (K C)

set_option maxHeartbeats 620000 in
-- The smooth and local graph adjunctions choose from the same proposition.
theorem regular_diagonal_eq [Smooth C.prestable.projection] :
    regularDiagonal C a hW = diagonalAdjunction C a := rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
