import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorMidpoint

/-! Continuous midpoint section and its physical FN readout with unchanged measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "SL₂" => SL(2, ℝ)
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u
local notation "Z₁" => BorderedWP.toMarkedClass ∘ u'
local notation "J₀" => UpperHalfPlane.J

open WP.Geometry.HyperbolicModel.Axial Classification WP.Geometry.HyperbolicCollar
open WP.V5.Local.CoreMarking
open scoped UpperHalfPlane

variable (e : MulAut (Deck G.val))
  (κ : BorderedWP.MarkedRepresentation P L → BorderedWP.MarkedRepresentation P L)
  (hκ : ∀ (r : BorderedWP.MarkedRepresentation P L) b,
    (κ r).val.hom b = reflectingPSL (r.val.hom (e b)))

open Observation WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
local notation "μ" => classReflection e κ hκ
local notation "Λ" => (Fin (pantsDimension g n) → ℝ)
local notation "W₀" => PositiveInternalCuffLengths g n


theorem continuous_halfGap : Continuous (halfGap F e κ hκ) :=
  (continuous_const (y := (1 / 2 : ℝ))).smul
    (((raw_continuous F).comp (continuous_classReflection e κ hκ)).sub (raw_continuous F))

theorem continuous_midpoint : Continuous (midpoint F e κ hκ) :=
  (shift_cont F).comp (continuous_id.prodMk (continuous_halfGap F e κ hκ))

theorem mid_section : WaistSection D (midpoint F e κ hκ ∘ zeroSection F) := by
  refine ⟨(continuous_midpoint F e κ hκ).comp (zero_is_section F).1,fun l => ?_⟩
  rw [Function.comp_apply,midpoint_waist,(zero_is_section F).2]

def centredFN : ClassicalFNCoordinates D L := sectionFN F (mid_section F e κ hκ)

theorem centred_measure :
    markedFNMeasure (centredFN F e κ hκ) = markedFNMeasure F :=
  section_measure F (mid_section F e κ hκ)

theorem centred_base (h : CuffReversal D e) (q : X₀) :
    basePoint (centredFN F e κ hκ) q = midpoint F e κ hκ q := by
  rw [centredFN, section_base, Function.comp_apply]
  exact midpoint_eq F e κ hκ h (base_waist F q)

theorem centred_raw (h : CuffReversal D e) (q : X₀) :
    raw (centredFN F e κ hκ) q = -halfGap F e κ hκ q := by
  change raw F q - raw F (midpoint F e κ hκ (basePoint F q)) = _
  rw [midpoint_eq F e κ hκ h (base_waist F q),midpoint_raw]
  funext i
  simp only [halfGap,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
  ring

theorem centred_reverse (h : CuffReversal D e) (q : X₀) :
    raw (centredFN F e κ hκ) (μ q) = -raw (centredFN F e κ hκ) q := by
  have hs := raw_mirror_sum F e κ hκ h (mirror_logs F e κ hκ h q)
  rw [add_comm _ (raw F q)] at hs
  have he := add_right_cancel hs
  rw [centred_raw F e κ hκ h,centred_raw F e κ hκ h,halfGap,halfGap,he,← neg_sub,smul_neg]

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
