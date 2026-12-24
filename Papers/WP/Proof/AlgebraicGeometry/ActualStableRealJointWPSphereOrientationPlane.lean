import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationGlobal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnnulusObstruction

/-! The physical length and the signed twist as real and imaginary coordinates. -/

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

def fnPlane (m : X₄) : ℂ :=
  Complex.equivRealProdCLM.symm
    (cuff (D₄) (0 : Fin 1) m, raw (Fᵢ) m (0 : Fin 1))

theorem fnPlane_injective : Function.Injective fnPlane := by
  intro m m' h
  have he := Complex.equivRealProdCLM.symm.injective h
  apply (Fᵢ).chart.injective
  apply Subtype.ext
  apply Prod.ext
  · funext j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [chart_length (Fᵢ), chart_length (Fᵢ)]
    exact congrArg Prod.fst he
  funext j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact congrArg Prod.snd he

theorem fnPlane_smooth {q : ℂ → X₄} {z : ℂ}
    (hq : ContDiffAt ℝ 1 (FQ ∘ q) z) : DifferentiableAt ℝ (fnPlane ∘ q) z := by
  obtain ⟨hl, ht⟩ := (smooth_parameters (Fᵢ) hq).2 (0 : Fin 1)
  exact Complex.equivRealProdCLM.symm.differentiableAt.comp z
    ((hl.differentiableAt one_ne_zero).prodMk (ht.differentiableAt one_ne_zero))

theorem fnPlane_jacobian {q : V → X₄} {x : V}
    (hq : DifferentiableAt ℝ (fnPlane ∘ q) x) :
    cuffPairing (Fᵢ) q x e₄ r₄ =
      let A := fderiv ℝ (fnPlane ∘ q) x
      (A e₄).re * (A r₄).im - (A r₄).re * (A e₄).im := by
  have hl : polarLength q = Complex.reCLM ∘ (fnPlane ∘ q) := rfl
  have ht : polarTwist q = Complex.imCLM ∘ (fnPlane ∘ q) := rfl
  rw [polar_cuff, hl, ht, fderiv_comp _ Complex.reCLM.differentiableAt hq,
    fderiv_comp _ Complex.imCLM.differentiableAt hq, Complex.reCLM.fderiv,
    Complex.imCLM.fderiv]
  rfl

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
