import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationReadSection

/-! The generic addition map is homogeneous and injective. -/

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

open ValuedPower ArbitraryLogarithmic

local notation "G" => kept F k h
local notation "O" => ValuedPower.chart (kept F k h)
local notation "P" => ValuedPower.chart F
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C (kept F k h))
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)

theorem raiseSection_embedding :
    GradedEmbedding (actualStablePowerPiece G) (actualStablePowerPiece F)
      (raiseSection F k h) :=
  Coefficients.embedding (X := F.prestable.curve) (M := line G) (N := line F)
    O A P B (addition F k h) (C G).covers (C F).covers F.prestable.projection
    (fun i => value_regular F k _ _ _ (i := i) inf_le_right)

theorem raiseSection_grade (d : ℕ) (x : ringOf G) (hx : x ∈ actualStablePowerPiece G d) :
    raiseSection F k h x ∈ actualStablePowerPiece F d :=
  (raiseSection_embedding F k h).grade d x hx

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
