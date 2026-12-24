import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEqualWaistRatio

/-! Calibrate by a reference surface and prove independence of the auxiliary words. -/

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


local notation "W₀" => PositiveInternalCuffLengths g n

def WaistSection (D : ReferencePants G P g) (σ : W₀ → X₀) : Prop :=
  Continuous σ ∧ ∀ l, waist D (σ l) = l.val

def sectionFN {σ : W₀ → X₀} (h : WaistSection D σ) : ClassicalFNCoordinates D L :=
  F.withContinuousTwistOrigin (raw F ∘ σ) ((raw_continuous F).comp h.1)

theorem point_independent (B : ClassicalFNCoordinates D L) (q : X₀) :
    waistPoint B q = waistPoint F q := by
  apply Subtype.ext
  exact (waist_chart B q).symm.trans (waist_chart F q)

theorem section_base {σ : W₀ → X₀} (h : WaistSection D σ) (q : X₀) :
    basePoint (sectionFN F h) q = σ (waistPoint F q) := by
  apply (sectionFN F h).chart.injective
  apply Subtype.ext
  apply Prod.ext
  · rw [← waist_chart (sectionFN F h),base_waist,← waist_chart (sectionFN F h),h.2]
    exact waist_chart F q
  change raw (sectionFN F h) (basePoint (sectionFN F h) q) = _
  rw [base_angle]
  have he : waistPoint F (σ (waistPoint F q)) = waistPoint F q := by
    apply Subtype.ext
    exact (waist_chart F _).symm.trans (h.2 _)
  change 0 = raw F (σ (waistPoint F q)) - raw F (σ (waistPoint F (σ (waistPoint F q))))
  rw [he,sub_self]

theorem auxiliary_ratio {Q R : Pair P L} {j : I₀} (h : Around D j Q R) (q : X₀) :
    upperSquare Q R q / upperSquare Q R (basePoint F q) = entryRatio F j q := by
  have hh := distance_gap F _ _ h (base_waist F q)
  rw [base_angle,Pi.zero_apply,sub_zero,← ratio_angle F j q,axialDistance,axialDistance] at hh
  apply Real.log_injOn_pos (div_pos (upper_square_pos h.1.1 _) (upper_square_pos h.1.1 _))
    (ratio_pos F j q)
  rw [Real.log_div (upper_square_pos h.1.1 _).ne' (upper_square_pos h.1.1 _).ne']
  linarith

theorem section_ratio {σ : W₀ → X₀} (hs : WaistSection D σ)
    {Q R : Pair P L} {j : I₀} (h : Around D j Q R) (q : X₀) :
    upperSquare Q R q / upperSquare Q R (σ (waistPoint F q)) =
      entryRatio (sectionFN F hs) j q := by
  rw [← auxiliary_ratio (sectionFN F hs) h,section_base]

theorem zero_is_section : WaistSection D (zeroSection F) := by
  constructor
  · exact F.chart.symm.continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  intro l
  rw [waist_chart F,zeroSection,Homeomorph.apply_symm_apply]

theorem section_measure {σ : W₀ → X₀} (h : WaistSection D σ) :
    BorderedWP.markedFNMeasure (sectionFN F h) = BorderedWP.markedFNMeasure F :=
  actual_bordered_markedFNMeasure_independent_twist_origin _ _
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
