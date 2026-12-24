import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGoldmanTwinWords
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanObservedChart

/-! Choose paired chamber observations directly on the actual pants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}
    {θ : RealModel (WP.dimension g n) → Fin (pantsDimension g n) → ℝ}


local notation "M₀" => BorderedWP.Moduli P L
variable {J : Identification g C} {H : BorderedWP.Moduli P L → ℝ}


open scoped ComplexConjugate
variable {a b : Fin (WP.dimension g n) → Pair P L}


theorem actual_adjacent (D : ReferencePants G P g) : AdjacentWords D :=
  GoldmanTwins.words D

include F in
theorem actual_probes : ∃ a b : I₀ → Pair P L, ∀ j, Around D j (a j) (b j) :=
  probes_of_adjacent F (actual_adjacent D)

def leftProbe := (actual_probes F).choose

def rightProbe := (actual_probes F).choose_spec.choose

theorem probes_around (j : I₀) : Around D j (leftProbe F j) (rightProbe F j) :=
  (actual_probes F).choose_spec.choose_spec j

def intrinsicFN : ClassicalFNCoordinates D L := observedFN F (probes_around F)

theorem intrinsic_length (j : I₀) (q : X₀) :
    ((intrinsicFN F).chart q).val.1 j = Real.log (axisSquare (leftProbe F j) q) := by
  rw [axis_exp F (probes_around F j).1.2.1,Real.log_exp]
  exact chart_length F q j

theorem intrinsic_angle (j : I₀) (q : X₀) :
    ((intrinsicFN F).chart q).val.2 j =
      Real.log (upperSquare (leftProbe F j) (rightProbe F j) q) / 2 := rfl

theorem intrinsic_chart_eq (F' : ClassicalFNCoordinates D L) :
    (intrinsicFN F).chart = (intrinsicFN F').chart := by
  apply Homeomorph.ext
  intro q
  apply Subtype.ext
  apply Prod.ext
  · funext j
    rw [intrinsic_length,intrinsic_length]
    rfl
  rfl

theorem intrinsic_measure :
    BorderedWP.markedFNMeasure (intrinsicFN F) = BorderedWP.markedFNMeasure F :=
  observed_measure F (probes_around F)

theorem intrinsic_smooth (hm : Represented m x) :
    ContDiffAt ℝ 1 (fun y => ((intrinsicFN F).chart (m y)).val) x := by
  have hw : ContDiffAt ℝ 1 (waist D ∘ m) x := contDiffAt_pi.mpr (hm.cuff_regular F)
  have he : (fun y => ((intrinsicFN F).chart (m y)).val) =
      fun y => ((waist D ∘ m) y,(axialList (leftProbe F) (rightProbe F) ∘ m) y) := by
    funext y
    rw [Function.comp_apply,waist_chart F]
    rfl
  rw [he]
  exact hw.prodMk (represented_angles (probes_around F) hm)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
