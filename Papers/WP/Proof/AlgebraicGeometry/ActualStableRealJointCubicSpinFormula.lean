import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinContour
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativePatchCancel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinIdentity

/-! Identify the physical residual with the moving-point residue on a single actual disc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


local notation "W₂" => heightWeight (hr := hr)

open scoped Real
open Physical.Liouville Genus

local notation "c₁" => complexify d₀
local notation "Δ" => Liouville.mirror ((1, Complex.I) : ℂ × ℂ)

set_option maxHeartbeats 1400000 in
-- The same disk system computes the metric on all tangent pairs, even at deficient rank.
theorem spin_gap_residue (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (i : J₀) {x : V} (hx : x ∈ interior hr i) :
    letI := hx.2.2
    ∃ S : Forget.Fibre.System (forget hr₁) ((domains hr₁).curve i (c₁ x)),
      ∀ u : V, fderiv ℝ ((forget hr).chartMap i) x u = 0 → ∀ v : V,
        K.spinGap i x u v = fderiv ℝ (K.moment i) x v +
          4 * π * (spinChartResidue hr hx.1 S (spinMain hr S) (c₁ u) (c₁ v)).im := by
  let _ := hx.2.2
  obtain ⟨S,hS⟩ := K.native_curvature hK hN i hx.2
  refine ⟨S,fun u hu v => ?_⟩
  have hv := spin_vertical_complex i hx u hu
  change fderiv ℝ (K.moment i) x v + K.N.metrics.curvature 0 i x ![u, v] = _
  rw [hS,spin_trace_main hr hx.1 S hv ((c₁) v)]

set_option maxHeartbeats 1600000 in
-- This is the covector in the band formula for any allowed vertical rotation.
theorem spin_gap_contour (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (i : J₀) {x : V} (hx : x ∈ interior hr i) :
    letI := hx.2.2
    ∃ S : Forget.Fibre.System (forget hr₁) ((domains hr₁).curve i (c₁ x)),
      let k := spinMain hr S
      ∀ u : V, fderiv ℝ ((forget hr).chartMap i) x u = 0 →
      ∀ b : ℂ → ℂ, b 0 = spinSpeed hr hx.1 S k (c₁ u) →
      ∀ r : ℝ, 0 < r → r < (S.disk k).small.r →
      DifferentiableOn ℂ b (Metric.closedBall 0 r) → ∀ v : V,
        K.spinGap i x u v = fderiv ℝ (K.moment i) x v -
          2 * (circleIntegral (fun z => b z *
            fibre_quadratic (spin_domain hr hx.1) S k (c₁ v) z) 0 r).re := by
  let _ := hx.2.2
  obtain ⟨S,hS⟩ := K.spin_gap_residue hK hN i hx
  refine ⟨S,?_⟩
  intro k u hu b hb r hr' hs ha v
  rw [hS u hu v,spin_loop_pair hr hx.1 S k (spin_main_at hr S)
    ((c₁) u) ((c₁) v) hb hr' hs ha,neg_mul,sub_eq_add_neg]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
