import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMirrorLift

/-! The conjugate identification reads the opposite form on the original atlas. -/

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

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "I₄" => Index (families h₄)
local notation "H₄" => Identification 0 (C₄)
local notation "Φ" => sectionFN (F₄) (zero_is_section (Fᵢ))

variable (J : Identification 0 (actualBorderedInversePrecompositionAction
    (actualWPPeripheral 0 4 h₄) 0 (actualGeometricMarkingGroup (actualWPPeripheral 0 4 h₄))))
  (e : MulAut (Deck (actualWPReference 0 4 h₄).val))
  (κ : MarkedRepresentation (actualWPPeripheral 0 4 h₄) 0 →
    MarkedRepresentation (actualWPPeripheral 0 4 h₄) 0)
  (he : ∀ j, IsConj ((P₄).generator j) (e ((P₄).generator j)) ∨
    IsConj ((P₄).generator j)⁻¹ (e ((P₄).generator j)))
  (hk : ∀ (u : Raw) a, (κ u).val.hom a = reflectingPSL (u.val.hom (e a)))
  (hj : ∀ (Z : Physical.Object 0 4) (h : Smooth Z.prestable.projection) (u : Raw),
    UniformizedBy h₄ Z u → J.proj Z h = toModuli (κ u))

include he hk hj

theorem mirror_pullback :
    CuffPullback (hr := h₄) (Φ) J (-intrinsic) := by
  apply single_pullback (F₄) (C₄) (by decide)
  intro j x hx
  obtain ⟨f, hf⟩ := regular_coordinates j x hx
  let r := κ ∘ f
  have h (z : V) (a) : (r z).val.hom a = reflectingPSL ((f z).val.hom (e a)) := hk _ a
  refine ⟨BorderedWP.toMarkedClass ∘ r, ?_⟩
  filter_upwards [hf] with y hy
  obtain ⟨hu, ⟨hs, hv⟩, hm⟩ := hy
  have hr := mirror_regular (g := 0) (n := 4) (u := f) (u' := r) e h hu
  refine ⟨represented_raw hr, ⟨hs, hj _ hs (f y) hv⟩, fun v w => ?_⟩
  change -(intrinsic j y ![v, w]) = _
  rw [hm]
  exact (four_mirror e he f r h hu v w).symm

theorem mirror_class (c : DegreeTwo h₄)
    (h : RepresentsCurrent h₄ c (-intrinsic)) : CuffClass h₄ c :=
  ⟨_, zero_is_section (Fᵢ), J, -intrinsic, mirror_pullback J e κ he hk hj, h⟩

theorem mirror_class_of_current
    (h : RepresentsCurrent h₄ ((2 * Real.pi ^ 2) • logarithmic h₄) (-intrinsic)) :
    HasCuffClass h₄ (cohomologyData 0 4) := by
  rw [cohomologyData_stable h₄]
  exact stableData_cuff_class h₄ (mirror_class J e κ he hk hj _ h)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
