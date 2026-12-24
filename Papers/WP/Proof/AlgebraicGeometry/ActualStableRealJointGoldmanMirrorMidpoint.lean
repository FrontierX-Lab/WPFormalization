import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorShift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReferenceSection

/-! The reflected twist fibre has one fixed point, its midpoint in physical coordinates. -/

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


def halfGap (q : X₀) : Λ := (1 / 2 : ℝ) • (raw F (μ q) - raw F q)

def midpoint (q : X₀) : X₀ := shift F q (halfGap F e κ hκ q)

theorem midpoint_fixed (h : CuffReversal D e) (q : X₀) :
    μ (midpoint F e κ hκ q) = midpoint F e κ hκ q := by
  have hm : raw F (μ q) - raw F q + -halfGap F e κ hκ q = halfGap F e κ hκ q := by
    funext i
    simp only [halfGap,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have he := congrArg (fun s => shift F q s) hm
  rw [shift_add,shift_gap F q (μ q) (mirror_logs F e κ hκ h q)] at he
  rw [midpoint,mirror_shift F e κ hκ h]
  exact he

theorem midpoint_waist (q : X₀) : waist D (midpoint F e κ hκ q) = waist D q := by
  rw [waist_chart F,midpoint,shift_chart,waist_chart F]

theorem midpoint_raw (q : X₀) :
    raw F (midpoint F e κ hκ q) = (1 / 2 : ℝ) • (raw F (μ q) + raw F q) := by
  funext i
  change (F.chart (shift F q (halfGap F e κ hκ q))).val.2 i = _
  rw [shift_chart]
  simp only [halfGap,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
  ring

theorem midpoint_eq (h : CuffReversal D e) {q r : X₀} (he : waist D q = waist D r) :
    midpoint F e κ hκ q = midpoint F e κ hκ r := by
  apply F.chart.injective
  apply Subtype.ext
  apply Prod.ext
  · rw [← waist_chart F,← waist_chart F,midpoint_waist,midpoint_waist,he]
  change raw F _ = raw F _
  rw [midpoint_raw,midpoint_raw,raw_mirror_sum F e κ hκ h (equal_logs he)]

theorem midpoint_unique (h : CuffReversal D e) {q r : X₀}
    (he : waist D q = waist D r) (hr : μ r = r) : midpoint F e κ hκ q = r := by
  rw [midpoint_eq F e κ hκ h he,midpoint,halfGap,hr,sub_self,smul_zero,shift_zero]

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
