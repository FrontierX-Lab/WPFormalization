import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowDeck
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowAverage

/-! The actual disk projection to the complete hyperbolic quotient. -/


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

def MarkedFlow.orbit : ℂ → OrbitSurface Γ₀ := (π₁) ∘ diskLift (T₀)

theorem MarkedFlow.orbit_eq (z : ℂ) {w : ℂ} (hw : w ∈ 𝔻₀) :
    flow.orbit z = flow.orbit w ↔ ∃ d : Wₙ, flow.deck d z = w := by
  rw [MarkedFlow.orbit, Function.comp_apply, Function.comp_apply,
    OrbitSurface.projection_eq_iff]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨a,ha⟩ := (J₀).surjective ((L₀).equivalence d)
    have hs : flow.r.val.hom a • diskLift (T₀) z = diskLift (T₀) w := by
      change ((J₀) a : PSL2) • diskLift (T₀) z = _
      rw [ha]
      exact (lift_action _ (L₀) d _).trans hd
    refine ⟨a, ?_⟩
    rw [MarkedFlow.deck, hs, diskRead_lift _ hw]
  rintro ⟨d,rfl⟩
  obtain ⟨a,ha⟩ := (L₀).equivalence.surjective ((J₀) d)
  refine ⟨a,?_⟩
  rw [flow.lift_deck]
  have hl := lift_action _ (L₀) a (diskLift (T₀) z)
  rw [ha] at hl
  exact hl.symm

theorem MarkedFlow.orbit_open {U : Set ℂ} (ho : IsOpen U) (hu : U ⊆ 𝔻₀) :
    IsOpen (flow.orbit '' U) := by
  have he : flow.orbit '' U = (π₁) '' (diskRead (T₀)⁻¹ ⁻¹' U) := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨diskLift (T₀) z, ?_,rfl⟩
      rwa [mem_preimage,diskRead_lift _ (hu hz)]
    rintro ⟨a,ha,rfl⟩
    have h' := diskLift_read (T₀)⁻¹ a
    rw [inv_inv] at h'
    exact ⟨_,ha,congrArg (π₁) h'⟩
  rw [he]
  exact (OrbitSurface.projection_isCoveringMap Γ₀).isOpenMap _
    (ho.preimage (continuous_iff_continuousAt.mpr fun _ => (diskRead_smooth _ _).continuousAt))

theorem MarkedFlow.orbit_smooth {z : ℂ} (hz : z ∈ 𝔻₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ flow.orbit z := by
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ flow.orbit z :=
    (((OrbitSurface.analytic_projection Γ₀) _).of_le (by simp)).comp z
      (diskLift_smooth _ hz)
  obtain ⟨hh,ha⟩ := contMDiffAt_iff_target.mp hd
  exact contMDiffAt_iff_target.mpr ⟨hh,contMDiffAt_iff_contDiffAt.mpr
    ((contMDiffAt_iff_contDiffAt.mp ha).restrict_scalars ℝ)⟩

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
