import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowBase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafAffineCurrent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedRecut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusIdentity
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSimpleCuffSides

/-! Select the actual simple axis and identify its normalized plane with the flow disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function
open Physical Physical.SmoothCurves Physical.Boundary
open Forget.Fibre Surface Weighted Filling Developing
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Stage1 WP.V5.Spectral.FilledWeightCocycle
open scoped Manifold

open Surface.Path
variable {g : ℕ} {h : 2 < 2 * g + 0}
    {i : Index (families h)} {x : RealModel (WP.dimension g 0)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g 0) x)).prestable.projection]
    (flow : Surface.Path.MarkedFlow h i x)

local notation "d₀" => WP.dimension g 0
local notation "V₀" => RealModel d₀
local notation "Y₀" => Pieces.curve (domains h) i (complexify d₀ x)
local notation "P₀" => actualWPPeripheral g 0 h
local notation "R₀" => actualWPReference g 0 h
local notation "D₀" => actualWPPants g 0 h
local notation "W₀" => Deck (Subtype.val (R₀))
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0


def flowImage : CofiniteSurfaceGroup :=
  ⟨FN.markedImage (completeMarking flow.r), (completeMarking flow.r).property.cofinite⟩

def flowEquiv : W₀ ≃* Deck (flowImage flow).val :=
  markedImageDeckEquiv (completeMarking flow.r)

theorem flow_axis (j : Fin d₀) :
    ∃ a : PSLAxis (flowImage flow).val, a.deck = flowEquiv flow ((D₀).axis j).deck ∧
      InjOn (WP.V5.Local.Representation.projection (flowImage flow).val ∘ a.axis) (Ico 0 a.period) ∧
      Nonempty (CutSides a) := by
  let cut := fun _ : Fin 1 => (D₀).axis j
  have hs : CutTree.IsSimpleCut (R₀).val cut :=
    ⟨fun _ => (D₀).simple j,fun i k h => (h (Subsingleton.elim i k)).elim⟩
  have hx := Holonomy.axial (actualWPStableFN g 0 h 0 (fun _ => le_rfl)) flow.r j
  obtain ⟨b,hb,hc⟩ := CutTree.exists_geometrically_transported_simple_axes
    (R₀).val (flowImage flow).val cut hs (flowEquiv flow) flow.F flow.base (fun _ => hx)
  exact ⟨b 0,hb 0,hc.1 0,actual_simple_psl_cuff_sides _ _ (hc.1 0)⟩

variable {a : PSLAxis (flowImage flow).val} (S : CutSides a)

local notation "𝕄" => (flowEquiv flow)
local notation "Γ₀" => Subtype.val (flowImage flow)

def readPlane (z : ℂ) := diskRead flow.b.toSL2R⁻¹ (liftPoint S z)
def writePlane (z : ℂ) := chartPoint S (diskLift flow.b.toSL2R z)

theorem read_inside (z : ℂ) : readPlane flow S z ∈ 𝔻₀ := diskRead_mem _ _

theorem read_write {z : ℂ} (hz : z ∈ 𝔻₀) : readPlane flow S (writePlane flow S z) = z := by
  rw [readPlane,writePlane,lift_chart,diskRead_lift _ hz]

theorem lift_read (z : ℂ) : diskLift flow.b.toSL2R (readPlane flow S z) = liftPoint S z := by
  simpa only [inv_inv,readPlane] using diskLift_read flow.b.toSL2R⁻¹ (liftPoint S z)

theorem write_read {z : ℂ} (hz : z ∈ upper) : writePlane flow S (readPlane flow S z) = z := by
  rw [writePlane,lift_read,chart_lift S hz]

theorem read_analytic {z : ℂ} (hz : z ∈ upper) : AnalyticAt ℂ (readPlane flow S) z := by
  have hl : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (liftPoint S) z :=
    (UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ S.normalization)
      (by simp) _).comp z (UpperHalfPlane.contMDiffAt_ofComplex hz)
  exact (contMDiffAt_iff_contDiffAt.mp
    ((diskRead_analytic flow.b.toSL2R⁻¹ _).comp z hl)).analyticAt

theorem write_analytic {z : ℂ} (hz : z ∈ 𝔻₀) : AnalyticAt ℂ (writePlane flow S) z := by
  have hl : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartPoint S) (diskLift flow.b.toSL2R z) :=
    (UpperHalfPlane.contMDiff_coe.comp
      (UpperHalfPlane.contMDiff_smul
        (g := Matrix.SpecialLinearGroup.mapGL ℝ S.normalization⁻¹) (by simp))) _
  exact (contMDiffAt_iff_contDiffAt.mp (hl.comp z (diskLift_analytic flow.b.toSL2R hz))).analyticAt

theorem read_move (d : Deck (flowImage flow).val) (z : ℂ) :
    readPlane flow S (coverMove S d z) = flow.deck ((𝕄).symm d) (readPlane flow S z) := by
  obtain ⟨e,rfl⟩ := (𝕄).surjective d
  rw [MulEquiv.symm_apply_apply,MarkedFlow.deck,lift_read]
  simp only [readPlane,lift_move]
  rfl

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
