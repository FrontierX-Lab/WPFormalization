import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationLift

/-! The signed coefficient in the fourth marked point is independent of the lift. -/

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

theorem tracks_det {z : ℂ} {q r : ℂ → X₄} (h : tracksAt q z) (k : tracksAt r z) :
    (fderiv ℝ (fnPlane ∘ q) z).det = (fderiv ℝ (fnPlane ∘ r) z).det := by
  let A : Y →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 1)
  let f := fun y => z + A y
  let g := f ∘ (c₀)
  have hf : AnalyticAt ℂ f ((c₀) 0) := analyticAt_const.add (A.analyticAt _)
  have h₀ : f ((c₀) 0) = z := by simp [f]
  have hd : ContDiffAt ℝ 1 g 0 :=
    (hf.contDiffAt.restrict_scalars ℝ).comp 0 (c₀).contDiff.contDiffAt
  have hc : Tendsto g (𝓝 0) (𝓝 z) := by
    have h₁ : g 0 = z := h₀
    exact h₁ ▸ hd.continuousAt.tendsto
  have ht : ‖fderiv ℂ f ((c₀) 0) ((c₀) e₄)‖ ^ 2 = 1 := by
    rw [show fderiv ℂ f ((c₀) 0) = A from (A.hasFDerivAt.const_add z).fderiv]
    change ‖((c₀) e₄) (0 : Fin 1)‖ ^ 2 = 1
    change ‖(complexify 1 e₄) 0‖ ^ 2 = 1
    simp [horizontal]
  have H (p : ℂ → X₄) (hp : tracksAt p z) :
      cuffPairing (Fᵢ) (p ∘ g) 0 e₄ r₄ = (fderiv ℝ (fnPlane ∘ p) z).det := by
    have hv : ContDiffAt ℝ 1 (FQ ∘ p) (f ((c₀) 0)) := by
      rw [h₀]
      unfold tracksAt at hp
      exact hp.self_of_nhds.1
    have hh := fnPlane_pull (q := p) (x := 0) hf hv
    simpa only [ht, mul_one, h₀] using hh
  rw [← H q h, ← H r k]
  apply single_cuff_unique (F₄) rfl
  unfold tracksAt at h k
  filter_upwards [hc.eventually h, hc.eventually k, hd.eventually (by simp)] with u hu hu' hh
  exact ⟨(single_represented_iff (F₄) rfl).mpr (hu.1.comp u hh),
    (single_represented_iff (F₄) rfl).mpr (hu'.1.comp u hh),
    (tracks_iff hu.2 hu'.2).mpr rfl⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
