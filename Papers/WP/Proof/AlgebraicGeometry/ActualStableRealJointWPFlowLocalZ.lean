import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowMobius

/-! The affine jump of the current under arbitrary changes of lifted coordinate. -/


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

def MarkedFlow.localZ (r : Y × ℂ → ℂ) (v : V) (z : ℂ) : Mat :=
  markedCurrent Jₙ (flow.branch r) a₀ (c₀ v) z

theorem MarkedFlow.localZ_deck (v : V) (d : Wₙ)
    (hr : flow.Reads w z B t a) (hs : flow.Reads (flow.deck d w) z' B' t' a') :
    flow.localZ a' v z' =
      velocity flow.regular v d + act ((flow.f x).val.hom d) (flow.localZ a v z) := by
  obtain ⟨ξ, hξ, h₀, hn, hb⟩ := flow.transition d hr.1 hs.1
  let R := Many.leafMove ξ
  have hh := flow.compare_mobius d (flow.anchor_compare d hr.1 hs.1 hξ h₀ hb)
  let α := fun y => (flow.f ((c₀).symm y)).val.hom d
  have hm := markedPath_change Jₙ (a := α) hr.2 hh (c₀ v)
  have he : R (a₀, z) = (a₀, z') := Prod.ext rfl h₀
  have hk : ∀ᶠ p in 𝓝 (R (a₀, z)), RegularMap (flow.branch a') p := he ▸ hs.2
  have hR : AnalyticAt ℂ R (a₀, z) := analyticAt_fst.prod hξ
  have ht : ∀ᶠ p in 𝓝 (a₀, z), RegularMap (flow.branch a' ∘ R) p := by
    filter_upwards [Many.leafMove_near hξ hn, hR.continuousAt.eventually hk] with p hp hp'
    exact (Many.leafMove_regular hp.1 hp.2 hp').1
  have hd := Drop.Genus.marked_transfer (c₀ v) hξ hn hk
  rw [h₀] at hd
  obtain ⟨_, hw⟩ := marked_current Jₙ hr.2
  obtain ⟨_, hu⟩ := marked_current Jₙ ht
  let γ := fun s : ℝ => x + s • v
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hγ₀ : γ 0 = x := by simp [γ]
  have hj := (velocity_along flow.regular γ hγ₀ hγ d).mul (hw (c₀ v)).1
  rw [Function.comp_apply, hγ₀] at hj
  unfold localZ
  rw [← hd]
  apply (hu (c₀ v)).1.unique
  apply hj.congr
  filter_upwards [hm] with s h'
  simpa [Function.comp_def, γ, α] using h'.symm

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
