import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedExactness
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationTarget

/-! The logarithmic differential commutes with adding an arbitrary labelled mark. -/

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

local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "moduleLine" => actualStableCanonicalModuleLine_arbitraryBase
local notation "frame" => actualValuationCanonicalFrame

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (pt R) g (n + 1)) (k : Fin (n + 1))
  (h : HasFiniteGeometricAutomorphisms (Relative.retained F k))

abbrev kept (h : HasFiniteGeometricAutomorphisms (Relative.retained F k)) :=
  actualStableSelectedMarks k.succAboveEmb F h

local notation "G" => kept F k h
local notation "inc" => actualStableMarkedLogarithmicTwist_inclusion

private theorem compose {X : Scheme.{0}} {I J M : X.Modules}
    (a : I ⟶ unit X) (b : J ⟶ I) :
    mapHom X (unit X) M a (𝟙 M) ≫ mapHom X I M b (𝟙 M) =
      mapHom X (unit X) M (b ≫ a) (𝟙 M) := by
  ext U φ
  let T := SheafOfModules.overFunctor X.ringCatSheaf U
  change T.map b ≫ (T.map a ≫ φ ≫ T.map (𝟙 M)) ≫ T.map (𝟙 M) =
    T.map (b ≫ a) ≫ φ ≫ T.map (𝟙 M)
  rw [T.map_id, T.map_comp, Category.comp_id, Category.comp_id, Category.assoc]

def oldIdeal : actualStableMarkingIdealModule F ⟶ actualStableMarkingIdealModule G :=
  Divisor.mapIdeal (show (Fresh.full F).ker ≤ (oldSub F k).ker from previous_le F k)

def addAt (M : F.prestable.curve.Modules) :
    actualStableMarkedLogarithmicTwist G M ⟶ actualStableMarkedLogarithmicTwist F M :=
  mapHom F.prestable.curve _ M (oldIdeal F k h) (𝟙 _)

def addition : line G ⟶ line F := addAt F k h (moduleLine F)

theorem inclusion_add (M : F.prestable.curve.Modules) :
    inc G M ≫ addAt F k h M = inc F M := by
  let u := inclusion (oldSub F k)
  have he : oldIdeal F k h ≫ u = inclusion (Fresh.full F) :=
    Divisor.mapIdeal_inclusion (show (Fresh.full F).ker ≤ (oldSub F k).ker from previous_le F k)
  change ((homUnitIso F.prestable.curve M).inv ≫
    mapHom F.prestable.curve _ M u (𝟙 M)) ≫
    mapHom F.prestable.curve _ M (oldIdeal F k h) (𝟙 M) = _
  rw [Category.assoc, compose, he]
  rfl

set_option maxHeartbeats 1100000 in
-- Both canonical atlases come from the same projection.
theorem differential_add {x : F.prestable.curve} (W : F.prestable.curve.affineOpens)
    (i : W.val ≤ (frame F x).originalOpen) (a : Γ(F.prestable.curve,W.val)) :
    (addition F k h).app W.val (differential G W i a) = differential F W i a := by
  let _ := F.prestable.proper
  let _ : F.prestable.curve.IsSeparated :=
    ⟨by rw [← terminal.comp_from F.prestable.projection]; infer_instance⟩
  let v := actualValuationAtlasDerivative (frame F) W.property i a
  exact congrArg (fun f : moduleLine F ⟶ line F => f.app W.val v)
    (inclusion_add F k h (moduleLine F))


end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
