import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationRaiseIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationRaiseEmbedding
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationPullGrade
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneActualLocalTriple

/-! Both inclusions of the logarithmic lattices on a generic stable deletion. -/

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

open ValuedPower ArbitraryLogarithmic
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "overLine" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase
local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt V) g n)
    (G : StableMarkedCurveFamily (pt V) g (n + 1))

local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap V K))
local notation "U" => cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "W" => cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)

local notation "res" => Spec.algebraMap V (ResidueField V)

variable [IsAlgClosed K] [Algebra ℂ V]
variable (k : Fin (n + 1))
    (h : HasFiniteGeometricAutomorphisms
      (Relative.retained
        (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))) k))
    (e : cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K))) ≅
      kept (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))) k h)

local notation "E" => kept W k h
variable (hr : 2 < 2 * g + n) {d : ℕ} (hd : 2 ≤ d)

include hr hd in
theorem raise_exists (x : ringOf F) (hx : x ∈ actualStablePowerPiece F d) :
    ∃ y ∈ actualStablePowerPiece G d,
      pull G t y = raiseSection W k h (forward e (pull F t x)) := by
  have hr' : 2 < 2 * g + (n + 1) := by omega
  obtain ⟨r,⟨v⟩⟩ := local_basis G hr' hd
  have hz := raiseSection_grade W k h d _ ((forward_mem e _).mpr (pull_mem F t hr hd x hx))
  rw [← (v.specialize t hr' hd).span] at hz
  exact raise_integral F G k h e x hx v.val v.mem (v.specialize res hr' hd).independent hz

include hr hd in
theorem lower_exists (x : ringOf G) (hx : x ∈ actualStablePowerPiece G d)
    (z : ringOf E) (hz : z ∈ actualStablePowerPiece E d)
    (he : pull G t x = raiseSection W k h z) :
    ∃ y ∈ actualStablePowerPiece F d, pull F t y = forward e.symm z := by
  obtain ⟨r,⟨v⟩⟩ := local_basis F hr hd
  have hz' := (forward_mem e.symm _).mpr hz
  rw [← (v.specialize t hr hd).span] at hz'
  exact lower_integral F G k h e x hx v.val v.mem (v.specialize res hr hd).independent z he hz'

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
