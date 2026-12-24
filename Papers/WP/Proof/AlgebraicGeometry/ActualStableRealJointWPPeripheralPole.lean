import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralCoordinate

/-! The affine coordinate has a simple zero at its label and a simple pole at infinity. -/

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

local notation "∞₄" => three h₄ 2

def poleOrder (t k : Fin 4) : ℤ :=
  (if t = k then 1 else 0) - (if ∞₄ = k then 1 else 0)

variable {C : U₄} [Smooth C.prestable.projection]

theorem pole_limit {D : Disk C.prestable.projection} {k t : Fin 4}
    (hk : D.point 0 = C.prestable.marks k) (ht : t ≠ ∞₄) {a : ℂ}
    (ha : marked h₄ t = loc h₄ C false a) :
    ∃ u : ℂ, u ≠ 0 ∧ Tendsto (fun z =>
      (read h₄ C false (parametrization h₄ D z) - a) / z ^ poleOrder t k)
        (𝓝[≠] 0) (𝓝 u) := by
  have hp : parametrization h₄ (C := C) D 0 = marked h₄ k := by
    apply Surface.ext
    rw [param_point _ _ (mem_ball_self D.pos), hk]
    rfl
  by_cases hi : k = ∞₄
  · subst k
    obtain ⟨w, h₀, hw, hn, hx⟩ := centre_read D true 0 (hp.trans (loc_infty h₄ C).symm)
    have hv := hw.hasDerivAt.tendsto_slope
    have hz : Tendsto (fun z : ℂ => a * z) (𝓝[≠] 0) (𝓝 (a * 0)) :=
      ((continuousAt_const.mul continuousAt_id).tendsto).mono_left nhdsWithin_le_nhds
    have hl := (hv.inv₀ hn).sub hz
    rw [mul_zero, sub_zero] at hl
    refine ⟨_, inv_ne_zero hn, hl.congr' ?_⟩
    filter_upwards [hv.eventually (eventually_ne_nhds hn),
      mem_nhdsWithin_of_mem_nhds hx] with z hz' h
    have h' : w z ≠ 0 := by
      intro he
      exact hz' (by simp [slope_def_field, he, h₀])
    have hq : loc h₄ C true (w z) = loc h₄ C false (w z)⁻¹ := by
      simpa only [inv_inv] using reciprocal h₄ C (inv_ne_zero h')
    rw [← h, hq, read_loc]
    simp [slope_def_field, poleOrder, ht, h₀, div_eq_mul_inv]
    ring
  obtain ⟨b, hb⟩ := finite_mark h₄ C k hi
  have h' := (mark_value h₄ C k b).mp hb
  obtain ⟨w, h₀, hw, hn, hx⟩ := centre_read D false b (hp.trans h')
  by_cases htk : t = k
  · subst k
    have he : b = a := loc_injective h₄ C false (h'.symm.trans ha)
    refine ⟨_, hn, hw.hasDerivAt.tendsto_slope.congr' ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hx] with z hz
    rw [← hz, read_loc]
    simp [slope_def_field, poleOrder, ht.symm, h₀, he]
  have hne : b - a ≠ 0 := by
    intro he
    have hm : marked h₄ t = marked h₄ k (C := C) := by rw [ha, h', sub_eq_zero.mp he]
    exact htk (Orders.marks_injective (C := C) (congrArg Surface.point hm))
  have hl : Tendsto (fun z => w z - a) (𝓝[≠] 0) (𝓝 (b - a)) := by
    rw [← h₀]
    exact (hw.continuousAt.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨_, hne, hl.congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hx] with z hz
  rw [← hz, read_loc]
  simp [poleOrder, htk, Ne.symm hi]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
