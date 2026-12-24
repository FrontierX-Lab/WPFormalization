import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistPeriod
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinFormula

/-! Compare the waist period and the marking contour on the same physical fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

open Physical OpenSmoothChartArrows MeasureTheory WP.External
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "V" => RealModel d₀
open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

open _root_.AlgebraicGeometry Physical.Holonomy Physical.Holonomy.Goldman
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open scoped MatrixGroups Matrix.Norms.Elementwise
local notation "W" => Deck (Subtype.val (actualWPReference g (n + 1) hr₁))
local notation "SL₂" => SL(2, ℝ)

variable {i : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}
    [Smooth ((domains (stable_succ hr)).curve i
      (complexify (WP.dimension g (n + 1)) x)).prestable.projection]
    (flow : Surface.Path.MarkedFlow (stable_succ hr) i x)

open scoped UpperHalfPlane
open Surface.Path Physical.Holonomy.Goldman.Periods.Filling.Developing


attribute [local instance] finiteType
open Genus
local notation "c₀" => complexify d₀

set_option maxHeartbeats 1800000 in
-- Both periods use the actual fibre quadratic differential. Every choice works for all v.
theorem spin_two_periods (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hc : MarkedFlow.Control hr₁ i flow) (hx : x ∈ K.strip i) :
    ∃ (S : Forget.Fibre.System (forget hr₁) ((domains hr₁).curve i (c₀ x)))
      (d : W) (A T : SL₂),
      let L := physicalLength ((flow.f x).val.hom d)
      let k := spinMain hr S
      NormalizesImageAxis (flow.f x).val d A ∧ (∀ c : W, ∀ j : ℕ, 2 ≤ j → c ^ j ≠ d) ∧
      0 < L ∧ L < 1 / 4 ∧ K.moment i x = L ^ 2 / 2 ∧
      (∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u) ∧
      (∀ u : ℍ, diskRead T (Axial.diagonal L • u) = flow.deck d (diskRead T u)) ∧
      ∀ u : V, fderiv ℝ ((forget hr).chartMap i) x u = 0 →
      ∀ b : ℂ → ℂ, b 0 = spinSpeed hr hx.1.1 S k (c₀ u) →
      ∀ ρ : ℝ, 0 < ρ → ρ < (S.disk k).small.r →
      DifferentiableOn ℂ b (Metric.closedBall 0 ρ) → ∀ v : V,
        K.spinGap i x u v = 2 *
          (L * (∫ r in (0 : ℝ)..L, (flow.waistLogQ T v r).re) -
            (circleIntegral (fun z => b z *
              fibre_quadratic (spin_domain hr hx.1.1) S k (c₀ v) z) 0 ρ).re) := by
  obtain ⟨S,hS⟩ := K.spin_gap_contour hK hN i hx.1
  obtain ⟨d,A,T,ha,hp,hL,hs,hm,ht,hd,hv⟩ := K.waist_quadratic_period flow hc hx
  refine ⟨S,d,A,T,ha,hp,hL,hs,hm,ht,hd,?_⟩
  intro u hu b hb ρ hρ hρ' hB v
  rw [hS u hu b hb ρ hρ hρ' hB v,hv v,intervalIntegral.integral_const_mul]
  ring

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
