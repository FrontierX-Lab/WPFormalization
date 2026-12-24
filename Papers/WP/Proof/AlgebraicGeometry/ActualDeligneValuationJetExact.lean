import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationRaiseEmbedding

/-! Zero jet criterion for adding one mark to a stable curve. -/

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

def represented {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (U : Submodule R A) (f : A →ₐ[R] B) (y : B) : Prop :=
  ∃ x ∈ U, f x = y

private theorem represented_exact (c : Chart F k) (d : ℕ) (y : ringOf F)
    (hy : y ∈ actualStablePowerPiece F d) :
    c.readJet d y = 0 ↔ represented (retainedPower F k d) (extend F k) y :=
  c.exact_iff d y hy

private theorem raised_exact (c : Chart F k) (d : ℕ) (y : ringOf F)
    (hy : y ∈ actualStablePowerPiece F d) :
    c.readJet d y = 0 ↔ represented (actualStablePowerPiece G d) (raiseSection F k h) y :=
  represented_exact F k c d y hy

theorem raise_exact (c : Chart F k) (d : ℕ) (y : ringOf F)
    (hy : y ∈ actualStablePowerPiece F d) :
    c.readJet d y = 0 ↔ ∃ x ∈ actualStablePowerPiece G d, raiseSection F k h x = y :=
  raised_exact F k h c d y hy

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
