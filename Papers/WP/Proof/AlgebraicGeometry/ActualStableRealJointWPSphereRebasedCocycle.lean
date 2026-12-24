import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereRebasedCompare

/-! Changes of affine inverse branch act on the current by the genuine velocity cocycle. -/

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

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "J₄" => Hermitian.J (WP.dimension 0 4)

variable {r s : Y × ℂ → ℍ} {z : ℂ}

def MarkedFlow.localZ (r : Y × ℂ → ℍ) (v : V) (z : ℂ) : Mat :=
  markedCurrent J₄ (flow.branch r) (c₀ x) (c₀ v) (flow.affineDisk z)

theorem MarkedFlow.localZ_deck (h : MarkedFlow.Control i flow) (v : V) (a : W₄)
    (hr : flow.At r z) (hs : flow.At s (flow.deck a z)) :
    flow.localZ s v (flow.deck a z) =
      velocity flow.regular v a + act ((flow.f x).val.hom a) (flow.localZ r v z) := by
  let α := fun y => (flow.f ((c₀).symm y)).val.hom a
  have hg := hr.2.2.mono fun _ hy => hy.1
  have hh := markedPath_change J₄ (a := α) hg (flow.compare_mobius h a hr hs) (c₀ v)
  obtain ⟨_, hw⟩ := marked_current J₄ hg
  obtain ⟨_, hu⟩ := marked_current J₄ (hs.2.2.mono fun _ hy => hy.1)
  let γ := fun t : ℝ => x + t • v
  have hd : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have ht : γ 0 = x := by simp [γ]
  have hj := (velocity_along flow.regular γ ht hd a).mul (hw (c₀ v)).1
  rw [Function.comp_apply, ht] at hj
  apply (hu (c₀ v)).1.unique
  apply hj.congr
  filter_upwards [hh] with t h'
  simpa [Function.comp_def, γ, α, flow.deck_proj] using h'.symm

theorem MarkedFlow.localZ_eq (h : MarkedFlow.Control i flow) (v : V) (hz : z ∈ 𝔻₀)
    (hr : flow.At r z) (hs : flow.At s z) :
    flow.localZ s v z = flow.localZ r v z := by
  have hs' : flow.At s (flow.deck 1 z) := by rw [flow.deck_one hz]; exact hs
  have he := flow.localZ_deck h v 1 hr hs'
  have ht := velocity_cocycle flow.regular v 1 1
  rw [one_mul, map_one, act_one] at ht
  have h₁ : velocity flow.regular v 1 = 0 := add_right_cancel (ht.symm.trans (zero_add _).symm)
  rw [flow.deck_one hz, h₁, map_one, act_one, zero_add] at he
  exact he

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
