import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationUnique
import Mathlib.Analysis.Normed.Module.Connected

/-! A well-defined density on the punctured plane and its injective local coordinates. -/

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

def fourthDensity (z : ℂ) : ℝ := by
  classical
  exact if h : z ∈ Ω then
    (fderiv ℝ (fnPlane ∘ (tracks_exists h).choose) z).det else 0

theorem density_eq {q : ℂ → X₄} {z : ℂ} (h : tracksAt q z) :
    (fderiv ℝ (fnPlane ∘ q) z).det = fourthDensity z := by
  classical
  have h' := h
  unfold tracksAt at h'
  obtain ⟨C, hc, ht, _⟩ := h'.self_of_nhds.2
  have h₁ := fourth C z ht
  have hz : z ∈ Ω := by simpa [not_or] using h₁
  rw [fourthDensity, dite_eq_left hz]
  exact tracks_det h (tracks_exists hz).choose_spec

theorem fourth_sign {x : ℂ} (hx : x ∈ Ω) (hn : fourthDensity x < 0) :
    ∀ z ∈ Ω, fourthDensity z ≤ 0 := by
  have hdim : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hc : IsConnected Ω := Set.Countable.isConnected_compl_of_one_lt_rank hdim
    ((Set.finite_singleton (1 : ℂ)).insert 0).countable
  intro z hz
  refine sign_propagation hc.isPreconnected ?_ hx hn hz
  intro w hw
  obtain ⟨q, hq⟩ := tracks_exists hw
  let U := {t | tracksAt q t}
  have hu : U ∈ 𝓝 w := by
    unfold tracksAt at hq
    exact hq.eventually_nhds
  have ht (t) (hh : t ∈ U) : ContDiffAt ℝ 1 (FQ ∘ q) t ∧ tracks t (q t) := by
    change tracksAt q t at hh
    unfold tracksAt at hh
    exact hh.self_of_nhds
  exact ⟨fnPlane ∘ q, U, hu, tracks_injective (fun t hh => (ht t hh).2),
    fun t hh => ⟨fnPlane_smooth (ht t hh).1, density_eq hh⟩⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
