import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationReadMap
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationDifferential
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationAlignment

/-! Readout of the inclusion of sections at an unmarked field-valued point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.CurveGenus
open ValuedLogarithmic IsLocalRing Opposite
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

section Homogeneous
open Coefficients
variable {X Y : Scheme.{0}} {M M' : X.Modules} {N : Y.Modules}
    {ι κ μ : Type} (O : ι → X.Opens) (F : Frames M O)
    (P : κ → X.Opens) (G : Frames M' P)
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (c : (Scheme.Modules.pullback f).obj M' ≅ N)
    (T : μ → Y.Opens) (H : Frames N T)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤) (hT : iSup T = ⊤)
    (a : M ⟶ M') (e : (Scheme.Modules.pullback f).map a ≫ c.hom = b.hom)

variable {R D : Type} [CommRing R] [CommRing D]
    (p : X ⟶ pt R) (q : Y ⟶ pt D)

include e in
private theorem read_map_hom :
    (actualRankOneSectionRing_groundPullbackToFrames P G T H p q f c hP hT).comp
        (groundMap O F P G a hO hP p).toRingHom =
    actualRankOneSectionRing_groundPullbackToFrames O F T H p q f b hO hT := by
  apply RingHom.ext
  exact read_map O F P G f b c T H hO hP hT a e p q

end Homogeneous

local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "moduleLine" => actualStableCanonicalModuleLine_arbitraryBase
local notation "frame" => actualValuationCanonicalFrame

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (pt R) g (n + 1)) (k : Fin (n + 1))
  (h : HasFiniteGeometricAutomorphisms (Relative.retained F k))

open ValuedPower ArbitraryLogarithmic

local notation "G" => kept F k h
local notation "O" => ValuedPower.chart (kept F k h)
local notation "P" => ValuedPower.chart F
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C (kept F k h))
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)

def raiseSection : ringOf G →ₐ[R] ringOf F :=
  Coefficients.groundMap (X := F.prestable.curve) (M := line G) (N := line F)
    O A P B (addition F k h) (C G).covers (C F).covers F.prestable.projection

theorem addition_pull_iso {L : Type} [Field L] (s : pt L ⟶ F.prestable.curve)
    (hs : Disjoint (Set.range s) (Set.range (sectionAt F k))) :
    IsIso ((Scheme.Modules.pullback s).map (addition F k h)) := by
  let _ : IsIso ((Scheme.Modules.pullback s).map (oldIdeal F k h)) := oldMap_iso F k s hs
  let M := moduleLine F
  let _ := actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base F s M
  let _ := actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base G s M
  have hi : IsIso ((Scheme.Modules.pullback s).map (addAt F k h M) ≫
      comparison s (actualStableMarkingIdealModule F) M) := by
    unfold addAt
    erw [comparison_naturality, (Scheme.Modules.pullback s).map_id]
    change IsIso (_ ≫ (homIso (pt L)
      (asIso ((Scheme.Modules.pullback s).map (oldIdeal F k h))).symm (Iso.refl _)).hom)
    infer_instance
  unfold addition
  exact IsIso.of_isIso_comp_right _ (comparison s (actualStableMarkingIdealModule F) M)

set_option maxHeartbeats 1400000 in
-- The two chosen sets of frames at the point need not be restrictions of each other.
theorem read_raise {L : Type} [Field L] {D : (pt L).Modules}
    (s : pt L ⟶ F.prestable.curve)
    (b : (Scheme.Modules.pullback s).obj (line F) ≅ D)
    (a : (Scheme.Modules.pullback s).obj (line G) ≅ D)
    (ha : (Scheme.Modules.pullback s).map (addition F k h) ≫ b.hom = a.hom)
    {ι : Type} (Q : ι → (pt L).Opens) (J : Atlas D Q) (hQ : iSup Q = ⊤) :
    (ValuedPower.read F Q J hQ s b).comp (raiseSection F k h).toRingHom =
      ValuedPower.read G Q J hQ s a := by
  have hv := @read_map_hom F.prestable.curve (pt L) (line G) (line F) D
    (Fin (C G).size) (Fin (C F).size) ι O A P B s a b Q J (C G).covers (C F).covers
    hQ (addition F k h) ha R L _ _ F.prestable.projection (𝟙 _)
  exact hv

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
