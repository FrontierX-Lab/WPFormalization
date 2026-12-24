import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLogAlong

/-! Specialize both actual powers without choosing auxiliary equations on the geometric fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction


open Deligne.Split.Vanishing ArbitraryLogarithmic

local notation "P" => Scheme.Modules.pullback
local notation "α₀" => Scheme.ΓSpecIso (CommRingCat.of ℂ)
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "I" C => actualStableMarkedLogarithmicTwist_inclusion C (K C)

variable {hr : 2 < 2 * g + n} {R : Type} [CommRing R]
    (C : StableMarkedCurveFamily (aff R) g n) [Smooth C.prestable.projection]
    (z : k ⟶ aff R)
    (B : Lift hr (cartesianStableFamily C z))
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)

local notation "D" => cartesianStableFamily C z
local notation "f" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable C)) z
local notation "a" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase C z
local notation "b" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase C z

open System.FrameGauge Deligne

omit [Smooth C.prestable.projection] in
theorem along_pull :
    ArbitraryLogarithmic.pull C z =
    actualRankOneSectionRing_pullbackToFrames (charts C) (A C).frame f b
      (A C).covers (charts D) (A D).frame (A D).covers := rfl

omit [Smooth C.prestable.projection] in
theorem pull_power {d : ℕ} (q : actualStablePowerPiece C d) :
    ArbitraryLogarithmic.pull C z q.val ∈ actualStablePowerPiece (D) d := by
  rw [along_pull]
  exact Coefficients.regraded (charts C) (A C).frame f b (A C).covers
    (charts D) (A D).frame (A D).covers d q.val q.property

def fibrePair (q : PowerPair C) : PowerPair D :=
  ⟨⟨_,pull_power C z q.cubic⟩,⟨_,pull_power C z q.quad⟩⟩

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
