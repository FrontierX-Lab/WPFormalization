import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationDensity

/-! All original four-marked charts read the same signed fourth-point area. -/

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
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable (i : Index (families h₄))
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)


open WP.Topology.PlanarJordanBridge
open scoped Real
local notation "A₀" => ℝ × ℝ
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "J₄" => SmoothCurves.rotation 1
local notation "B₃" => StableMarkedCurveFamily G₀ 0 3
local notation "S₀" => (Set.prod (Ioc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) 1))
local notation "A₁" => (Set.prod (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) 1))

open Monodromy

local notation "GQ" => genusZero_moduli h₄
local notation "FQ" => coords (Fᵢ)
local notation "Ω" => ({(0 : ℂ), 1} : Set ℂ)ᶜ
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4
local notation "M₀" => BorderedWP.Moduli (P₄) 0

theorem intrinsic_fourth (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∃ z ∈ Ω, ∃ t : ℝ, intrinsic i x ![e₄, r₄] = fourthDensity z * t ^ 2 := by
  obtain ⟨f, hf, h⟩ := moving_label h₄ i x hx (3 : Fin 4) (by decide)
  let g := f ∘ (c₀)
  have hz : g x ∈ Ω := by
    obtain ⟨hs, hh⟩ := h.self_of_nhds
    simpa [g, not_or] using fourth (Y₀ x) (f ((c₀) x)) hh
  obtain ⟨q, hq⟩ := tracks_exists hz
  refine ⟨g x, hz, ‖fderiv ℂ f (c₀ x) ((c₀) e₄)‖, ?_⟩
  rw [← density_eq hq]
  unfold tracksAt at hq
  refine Eq.trans ?_ (fnPlane_pull (q := q) (x := x) hf hq.self_of_nhds.1)
  refine intrinsic_apply i x hx (q := q ∘ g) ?_ _ _
  have hg : ContDiffAt ℝ 1 g x :=
    (hf.contDiffAt.restrict_scalars ℝ).comp x (c₀).contDiff.contDiffAt
  filter_upwards [h, hg.continuousAt.eventually hq, hg.eventually (by simp)] with u hu hu' hd
  obtain ⟨hs, hh⟩ := hu
  obtain ⟨hc, ⟨C, hC, h', he⟩⟩ := hu'
  refine ⟨(single_represented_iff (F₄) rfl).mpr (hc.comp u hd), hs, ?_⟩
  exact (((GQ).classify _ _ hs hC).mpr (same_fourth _ C hh h')).trans he

theorem fourth_nonpositive (z : ℂ) (hz : z ∈ Ω) : fourthDensity z ≤ 0 := by
  obtain ⟨j, x, hx, hn⟩ := intrinsic_negative
  obtain ⟨w, hw, t, he⟩ := intrinsic_fourth j x hx
  apply fourth_sign hw _ z hz
  rw [he] at hn
  exact lt_of_not_ge (fun h => hn.not_ge (mul_nonneg h (sq_nonneg t)))

theorem intrinsic_nonpositive (x : V) (hx : x ∈ smoothOpen h₄ i) :
    intrinsic i x ![e₄, r₄] ≤ 0 := by
  obtain ⟨z, hz, t, he⟩ := intrinsic_fourth i x hx
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (fourth_nonpositive z hz) (sq_nonneg t)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
