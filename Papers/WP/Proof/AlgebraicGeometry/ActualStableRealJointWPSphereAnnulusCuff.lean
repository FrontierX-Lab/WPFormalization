import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnnulusTangents

/-! Evaluation of the oriented cuff pairing after a smooth change of parameter. -/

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

def polarLength {T : Type} (q : T → X₄) : T → ℝ := cuff (D₄) (0 : Fin 1) ∘ q

def polarTwist {T : Type} (q : T → X₄) (x : T) : ℝ := raw (Fᵢ) (q x) (0 : Fin 1)

theorem polar_cuff (q : V → X₄) (z v w : V) :
    cuffPairing (Fᵢ) q z v w =
      fderiv ℝ (polarLength q) z v * fderiv ℝ (polarTwist q) z w -
      fderiv ℝ (polarLength q) z w * fderiv ℝ (polarTwist q) z v := by
  unfold cuffPairing
  have he : (Finset.univ : Finset (Fin (WP.dimension 0 4))) = {(0 : Fin 1)} := by
    ext k
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr
      (Subsingleton.elim (α := Fin 1) _ _))
  rw [he, Finset.sum_singleton]
  rfl

theorem polar_section {q : A₀ → X₄} {z : ℝ × ℝ}
    (hq : ContDiffAt ℝ 1 (coords (Fᵢ) ∘ q) z) :
    cuffPairing (Fᵢ) (q ∘ polarCenter z) 0 e₄ r₄ =
      polarArea (polarLength q) (polarTwist q) z := by
  obtain ⟨hl, ht⟩ := (smooth_parameters (Fᵢ) hq).2 (0 : Fin 1)
  have H (g : A₀ → ℝ) (hg : ContDiffAt ℝ 1 g z) (u : V) :
      fderiv ℝ (g ∘ polarCenter z) 0 u = fderiv ℝ g z (polarAxes u) := by
    have hh : DifferentiableAt ℝ g (polarCenter z 0) := by
      rw [polar_center]
      exact hg.differentiableAt one_ne_zero
    rw [fderiv_comp _ hh (polar_linear z).differentiableAt, polar_center, (polar_linear z).fderiv]
    rfl
  rw [polar_cuff, show polarLength (q ∘ polarCenter z) = polarLength q ∘ polarCenter z from rfl,
    show polarTwist (q ∘ polarCenter z) = polarTwist q ∘ polarCenter z from rfl,
    H (polarLength q) hl, H (polarTwist q) ht,
    H (polarLength q) hl, H (polarTwist q) ht, polar_axes.1, polar_axes.2]
  rfl

theorem polar_pull {q : V → X₄} {f : A₀ → V} {z : ℝ × ℝ}
    (hq : Represented q (f z)) (hf : ContDiffAt ℝ 1 f z) :
    polarArea (polarLength (q ∘ f)) (polarTwist (q ∘ f)) z =
      cuffPairing (Fᵢ) q (f z) (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1)) := by
  obtain ⟨hl, ht⟩ := (smooth_parameters (Fᵢ) (intrinsic_regular (F₄) hq)).2 (0 : Fin 1)
  have H (g : V → ℝ) (hg : ContDiffAt ℝ 1 g (f z)) (u : ℝ × ℝ) :
      fderiv ℝ (g ∘ f) z u = fderiv ℝ g (f z) (fderiv ℝ f z u) := by
    rw [fderiv_comp _ (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)]
    rfl
  rw [polar_cuff, polarArea,
    show polarLength (q ∘ f) = polarLength q ∘ f from rfl,
    show polarTwist (q ∘ f) = polarTwist q ∘ f from rfl,
    H (polarLength q) hl, H (polarTwist q) ht,
    H (polarLength q) hl, H (polarTwist q) ht]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
