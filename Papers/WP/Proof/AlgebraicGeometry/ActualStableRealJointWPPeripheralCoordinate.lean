import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralAffineLog

/-! Local degree of a projective coordinate in the given marked disk. -/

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
variable {i : Index (families h₄)}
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


open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

open scoped Matrix.Norms.Elementwise
local notation "W₄" => Deck (Subtype.val (R₄))
variable {x : V} [Smooth ((domains h₄).curve i (c₀ x)).prestable.projection]
variable (flow : MarkedFlow i x)


open scoped Real
local notation "τ" => (2 * ↑π * Complex.I)

variable {C : U₄} [Smooth C.prestable.projection]

theorem centre_read (D : Disk C.prestable.projection) (b : Bool) (a : ℂ)
    (h : parametrization h₄ (C := C) D 0 = loc h₄ C b a) :
    ∃ w : ℂ → ℂ, w 0 = a ∧ DifferentiableAt ℂ w 0 ∧ deriv w 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, loc h₄ C b (w z) = parametrization h₄ D z := by
  let p := parametrization h₄ (C := C) D
  let k := coordinate h₄ (C := C) D
  let q := loc h₄ C b
  let w := read h₄ C b ∘ p
  have hm : diskChart h₄ C D ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h₄ C) :=
    subset_maximalAtlas (in_atlas h₄ C D)
  have hz : (0 : ℂ) ∈ (diskChart h₄ C D).target := mem_ball_self D.pos
  have hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ p 0 := contMDiffAt_symm_of_mem_maximalAtlas hm hz
  have he : w 0 = a := by
    unfold w p
    rw [Function.comp_apply, h, read_loc]
  have hd : DifferentiableAt ℂ w 0 := by
    have hr' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (read h₄ C b) (p 0) := by
      rw [show p 0 = _ from h]
      exact read_analytic h₄ C b a
    exact (contMDiffAt_iff_contDiffAt.mp (hr'.comp _ hp)).differentiableAt (by simp)
  have hn : p 0 ≠ loc h₄ C (!b) 0 := (loc_range h₄ C b (p 0)).mp ⟨a, h⟩
  have hf : ∀ᶠ z in 𝓝 0, q (w z) = p z := by
    filter_upwards [hp.continuousAt.eventually
      (isClosed_singleton.isOpen_compl.eventually_mem hn)] with z h'
    obtain ⟨u, hu⟩ := (loc_range h₄ C b (p z)).mpr h'
    unfold w q
    rw [Function.comp_apply, hu, read_loc]
  refine ⟨w, he, hd, ?_, hf⟩
  have ht : q (w 0) ∈ (diskChart h₄ C D).source := by
    rw [hf.self_of_nhds]
    exact (diskChart h₄ C D).map_target hz
  have hu : DifferentiableAt ℂ (k ∘ q) (w 0) := by
    have h' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (k ∘ q) (w 0) :=
      (contMDiffAt_of_mem_maximalAtlas hm ht).comp _ (loc_analytic h₄ C b _)
    exact (contMDiffAt_iff_contDiffAt.mp h').differentiableAt (by simp)
  have hi : (k ∘ q) ∘ w =ᶠ[𝓝 0] id := by
    filter_upwards [hf, ball_mem_nhds (0 : ℂ) D.pos] with z hz' h'
    rw [Function.comp_apply, Function.comp_apply, hz']
    exact (localEquiv h₄ (C := C) D).right_inv h'
  have h' := hi.deriv_eq
  rw [deriv_comp _ hu hd, deriv_id] at h'
  exact right_ne_zero_of_mul (h'.trans_ne one_ne_zero)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
