import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueJumpSmooth

/-! Global scalar primitives for the actual disk action and its trace jump. -/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families h)}
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g n h
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow h i x)


open Pieces.Moving Pieces.Moving.FibreIntegral
local notation "X" => Surface h (Y₀ x)
local notation "a₀" => c₀ x
local notation "above₀" => Variation.above (hr := h) (j := i) (x := a₀)
local notation "place" => Point X₀
local notation "germ" => System.FamilyGerm (P := domains h) (j := i)
variable {z w : ℂ}
variable {B : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a : Model (WP.dimension g n) × ℂ → ℂ}

variable {B' : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t' : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a' : Model (WP.dimension g n) × ℂ → ℂ} {z' : ℂ}
open Surface.Sphere

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension g n)

local notation "Γ₀" => linearGroup (markedImage (MarkedFlow.r flow))
local notation "π₁" => OrbitSurface.projection (Γ₀)
local notation "T₀" => UpperHalfPlane.toSL2R (MarkedFlow.b flow)
local notation "J₀" => markedImageDeckEquiv (completeMarking (MarkedFlow.r flow))
local notation "L₀" => classicalLift (Deck (markedImage (MarkedFlow.r flow)))
  (And.right (Subtype.property (markedImage (MarkedFlow.r flow))))

theorem MarkedFlow.sheets : Sheets (𝔻₀) flow.deck flow.orbit := by
  refine ⟨isOpen_ball,fun _ hz => flow.deck_one hz,flow.deck_mul,flow.deck_mem,
    fun a _ hz => flow.deck_smooth a hz,fun z _ => flow.deck_free z,?_,
    fun _ hz => flow.orbit_smooth hz,fun _ ho hu => flow.orbit_open ho hu,?_,?_⟩
  · intro z hz w _
    rw [eq_comm,flow.orbit_eq _ hz]
    exact exists_congr fun _ => eq_comm
  · intro q
    obtain ⟨v,rfl⟩ := OrbitSurface.projection_surjective Γ₀ q
    have hv := diskLift_read (T₀)⁻¹ v
    rw [inv_inv] at hv
    exact ⟨_,diskRead_mem _ _,congrArg (π₁) hv⟩
  intro z hz
  obtain ⟨r,hr,hi⟩ := flow.projection_inj hz
  obtain ⟨s,hs,hu⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro v hv w hw he
  have hw' := hu (ball_subset_ball (min_le_right _ _) hw)
  exact hi (ball_subset_ball (min_le_left _ _) hv) (ball_subset_ball (min_le_left _ _) hw)
    ((flow.projection_eq _ hw').mpr ((flow.orbit_eq _ hw').mp he))

variable {u v : RealModel (WP.dimension g n)}


local notation "U₀" => velocity (MarkedFlow.regular flow) u
local notation "V₀" => velocity (MarkedFlow.regular flow) v
local notation "ρ₀" => MarkedFlow.f flow x
variable {q : Deck (Subtype.val (actualWPReference g n h)) → ℝ} {Z K : ℂ → Mat}

theorem MarkedFlow.trace_scalar (hz : cup ρ₀ U₀ V₀ = diff q)
    (hs : ∀ p ∈ 𝔻₀, ContDiffAt ℝ ∞ K p)
    (hk : ∀ a p, p ∈ 𝔻₀ →
      K (flow.deck a p) = (V₀) a + act ((ρ₀).val.hom a) (K p)) :
    ∃ f : ℂ → ℝ, (∀ p ∈ 𝔻₀, ContDiffAt ℝ ∞ f p) ∧
      ∀ a p, p ∈ 𝔻₀ → f (flow.deck a p) = traceJump ρ₀ U₀ q a (K p) + f p := by
  apply flow.sheets.scalar (J := fun a p => traceJump ρ₀ U₀ q a (K p))
  · exact fun a p hp => traceJump_smooth (hs p hp) _ _ _ _
  intro a b p hp
  rw [traceJump_mul (velocity_cocycle flow.regular u) hz, hk b p hp]


end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
