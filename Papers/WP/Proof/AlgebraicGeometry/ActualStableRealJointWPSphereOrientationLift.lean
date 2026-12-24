import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationTracks

/-! Smooth lifts of the fourth coordinate give injective local Fenchel–Nielsen coordinates. -/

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

def tracksAt (q : ℂ → X₄) (z : ℂ) : Prop :=
  ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 (FQ ∘ q) w ∧ tracks w (q w)

theorem tracks_exists {z : ℂ} (hz : z ∈ Ω) : ∃ q, tracksAt q z := by
  obtain ⟨C, hc, hC⟩ := fourth_realized hz
  obtain ⟨j, y, hy, h⟩ := fourth_lift C hC
  let l := (c₀).symm ∘ y
  have hl : ContDiffAt ℝ 1 l z :=
    (c₀).symm.contDiff.contDiffAt.comp z (hy.contDiffAt.restrict_scalars ℝ)
  obtain ⟨_, hv, _⟩ := h.self_of_nhds
  have hv' : l z ∈ smoothOpen h₄ j := hv
  let q := localSection j (l z) hv'
  refine ⟨q ∘ l, ?_⟩
  unfold tracksAt
  filter_upwards [h, hl.continuousAt.eventually (local_section j (l z) hv'),
    hl.eventually (by simp)] with w hw hw' hw''
  obtain ⟨hs, _, he⟩ := hw
  obtain ⟨hm, hs', hn⟩ := hw'
  refine ⟨(intrinsic_regular (F₄) hm).comp w hw'', ?_⟩
  have ht : (c₀) (l w) = y w := (c₀).apply_symm_apply _
  refine ⟨(domains h₄).curve j (y w), hs, he, ?_⟩
  have hh : ∃ h, (GQ).proj ((domains h₄).curve j (c₀ (l w))) h =
      forgetMarking (P₄) 0 (q (l w)) := ⟨hs', hn⟩
  rw [ht] at hh
  exact hh.choose_spec

theorem tracks_injective {q : ℂ → X₄} {U : Set ℂ} (h : ∀ z ∈ U, tracks z (q z)) :
    InjOn (fnPlane ∘ q) U := by
  intro z hz w hw he
  apply (tracks_iff (h z hz) (h w hw)).mp
  exact congrArg (forgetMarking (P₄) 0) (fnPlane_injective he)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
