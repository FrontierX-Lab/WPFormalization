import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinGap

/-! Relate the physical residual covector to the integral of the vertical fibre primitive. -/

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

open Physical.Liouville Genus

local notation "c₁" => complexify d₀
local notation "Δ" => Liouville.mirror ((1, Complex.I) : ℂ × ℂ)

theorem spin_vertical_complex (i : J₀) {x : V} (hx : x ∈ interior hr i)
    (u : V) (hu : fderiv ℝ ((forget hr).chartMap i) x u = 0) :
    fderiv ℂ ((forget hr).onChart i) ((c₁) x) ((c₁) u) = 0 := by
  have ha := (((forget hr).analytic i _ hx.1).differentiableAt.hasFDerivAt.restrictScalars
    ℝ).comp x (c₁).hasFDerivAt
  have hd := (complexify (WP.dimension g n)).symm.hasFDerivAt.comp x ha
  rw [Projection.chartMap,hd.fderiv] at hu
  exact (complexify (WP.dimension g n)).symm.injective (hu.trans (map_zero _).symm)

set_option maxHeartbeats 1400000 in
-- The operator measured against the waist period is computed on the same actual fibre.
theorem spin_gap_native (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (i : J₀) {x : V} (hx : x ∈ interior hr i) :
    letI := hx.2.2
    ∃ S : Forget.Fibre.System (forget hr₁) ((domains hr₁).curve i (c₁ x)),
      ∀ u : V, fderiv ℝ ((forget hr).chartMap i) x u = 0 → ∀ v : V,
        K.spinGap i x u v = fderiv ℝ (K.moment i) x v -
          4 * ∑ j, ∫ z, S.weight j j z *
            (dz Δ (spinPrimitive hr hx.1 S j (c₁ u) (c₁ v)) z).im := by
  let _ := hx.2.2
  obtain ⟨S,hS⟩ := K.native_curvature hK hN i hx.2
  refine ⟨S,fun u hu v => ?_⟩
  change fderiv ℝ (K.moment i) x v + K.N.metrics.curvature 0 i x ![u, v] = _
  rw [hS]
  have hi := spin_native hr hx.1 S (spin_vertical_complex i hx u hu) ((c₁) v)
  rw [hi,neg_mul,sub_eq_add_neg]

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
