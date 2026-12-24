import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralAffineLog

/-! On a negative half-plane the logarithmic deck jump equals the order at zero. -/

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

theorem logarithmic_jump {H U : ℂ → ℂ} {R : ℝ} {m : ℤ} {u : ℂ} (hu : u ≠ 0)
    (hU : Tendsto U (𝓝[≠] (0 : ℂ)) (𝓝 u))
    (h : ∀ z : ℂ, z.re < R → ContinuousAt H z ∧
      Complex.exp (H z) / Complex.exp z ^ m = U (Complex.exp z)) :
    ∃ z : ℂ, z.re < R ∧ H (z + τ) - H z = (m : ℂ) * τ := by
  let Q := ball u ‖u‖
  obtain ⟨L, hL, he⟩ := logarithm_ball (o := u) (norm_pos_iff.mpr hu)
    (continuousOn_id (s := Q)) (by
      intro w hw h'
      change w = 0 at h'
      subst w
      simp at hw)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp
    (hU (ball_mem_nhds _ (norm_pos_iff.mpr hu)))
  let T := min R (Real.log δ)
  let A := {z : ℂ | z.re < T}
  have ht {z : ℂ} (hz : z ∈ A) : z.re < R := lt_of_lt_of_le hz (min_le_left _ _)
  let D (z : ℂ) := H z - (m : ℂ) * z
  have hc : ContinuousOn D A :=
    fun z hz => ((h z (ht hz)).1.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hm (z) (hz : z ∈ A) : Complex.exp (D z) = U (Complex.exp z) := by
    unfold D
    rw [Complex.exp_sub, Complex.exp_int_mul, (h z (ht hz)).2]
  have hf : MapsTo (Complex.exp ∘ D) A Q := by
    intro z hz
    rw [Function.comp_apply, hm z hz]
    apply hd
    refine ⟨mem_ball_zero_iff.mpr ?_, Complex.exp_ne_zero _⟩
    rw [Complex.norm_exp, ← Real.log_lt_log_iff (Real.exp_pos _) hδ, Real.log_exp]
    exact lt_of_lt_of_le hz (min_le_right _ _)
  have ha : IsPreconnected A :=
    (convex_halfSpace_lt Complex.reLm.isLinear T).isPreconnected
  let v : ℂ := ↑(T - 1)
  have hv : v ∈ A := by
    change ((↑(T - 1) : ℂ)).re < T
    simpa only [Complex.ofReal_re] using sub_lt_self T one_pos
  have hv' : v + τ ∈ A := by
    change (v + τ).re < T
    simpa using (show v.re < T from hv)
  have hc' := hL.comp (Complex.continuous_exp.comp_continuousOn hc) hf
  have h' := constant_increment ha hc hc' (fun _ hz => (he _ (hf hz)).symm) hv' hv
  simp only [Function.comp_apply, hm _ hv', hm _ hv, Complex.exp_periodic v] at h'
  have hd' : D (v + τ) = D v := sub_left_inj.mp h'
  unfold D at hd'
  refine ⟨v, ht hv, ?_⟩
  rw [mul_add] at hd'
  linear_combination hd'

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
