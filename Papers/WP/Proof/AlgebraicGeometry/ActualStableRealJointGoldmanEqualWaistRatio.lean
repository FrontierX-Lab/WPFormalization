import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanIntrinsicComparison

/-! Recover the angle of any physical chart from a ratio of upper squares at equal waist. -/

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


def zeroSection (l : PositiveInternalCuffLengths g n) : X₀ :=
  F.chart.symm ⟨(l.val,0),l.property⟩

def waistPoint (q : X₀) := positiveFNInternalLengths (F.chart q)

def basePoint (q : X₀) := zeroSection F (waistPoint F q)

theorem base_waist (q : X₀) : waist D (basePoint F q) = waist D q := by
  rw [waist_chart F,waist_chart F,basePoint,zeroSection,Homeomorph.apply_symm_apply]
  rfl

theorem base_angle (q : X₀) : raw F (basePoint F q) = 0 := by
  rw [raw,basePoint,zeroSection,Homeomorph.apply_symm_apply]

theorem base_gap (q : X₀) :
    axialList (leftProbe F) (rightProbe F) q -
      axialList (leftProbe F) (rightProbe F) (basePoint F q) = raw F q := by
  rw [angular_gap F (probes_around F) (base_waist F q),base_angle,sub_zero]

def calibrated : X₀ ≃ₜ X₀ := F.chart.trans (intrinsicFN F).chart.symm

theorem calibrated_chart (q : X₀) : (intrinsicFN F).chart (calibrated F q) = F.chart q :=
  (intrinsicFN F).chart.apply_symm_apply _

theorem calibrated_waist (q : X₀) : waist D (calibrated F q) = waist D q := by
  rw [waist_chart (intrinsicFN F),calibrated_chart,waist_chart F]

theorem calibrated_axis (j : I₀) (q : X₀) :
    axisSquare (leftProbe F j) (calibrated F q) = axisSquare (leftProbe F j) q := by
  rw [axis_exp F (probes_around F j).1.2.1,axis_exp F (probes_around F j).1.2.1]
  exact congrArg Real.exp (congrFun (calibrated_waist F q) j)

def entryRatio (j : I₀) (q : X₀) :=
  upperSquare (leftProbe F j) (rightProbe F j) q /
    upperSquare (leftProbe F j) (rightProbe F j) (basePoint F q)

theorem ratio_pos (j : I₀) (q : X₀) : 0 < entryRatio F j q :=
  div_pos (upper_square_pos (probes_around F j).1.1 _)
    (upper_square_pos (probes_around F j).1.1 _)

theorem ratio_angle (j : I₀) (q : X₀) : Real.log (entryRatio F j q) / 2 = raw F q j := by
  rw [entryRatio,Real.log_div (upper_square_pos (probes_around F j).1.1 _).ne'
    (upper_square_pos (probes_around F j).1.1 _).ne',sub_div]
  exact congrFun (base_gap F q) j

theorem calibrated_upper (j : I₀) (q : X₀) :
    upperSquare (leftProbe F j) (rightProbe F j) (calibrated F q) = entryRatio F j q := by
  have he := intrinsic_angle F j (calibrated F q)
  rw [calibrated_chart] at he
  have hh := he.symm.trans (ratio_angle F j q).symm
  have hl := (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp hh
  exact Real.log_injOn_pos (upper_square_pos (probes_around F j).1.1 _) (ratio_pos F j q) hl

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
