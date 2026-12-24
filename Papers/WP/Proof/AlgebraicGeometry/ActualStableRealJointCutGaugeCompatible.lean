import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeInterior

/-! Identify the cusp curvature and primitive exactly on the smaller presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff

open Physical.SmoothCurves Physical.Boundary Weak


theorem small_compatible {k : ℕ} {f : J₀ → V → Alt d₀ k}
    (h : CompatibleOn (Z₁) (smoothOpen hr₁) f) :
    CompatibleOn (Y₀) (interior hr) f := by
  intro e x hx hs
  obtain ⟨b,hi,hj,hb,he⟩ := source_arrow hr e hx
  have hu : x ∈ smoothOpen hr₁ b.i := hi.symm ▸ (show x ∈ smoothOpen hr₁ e.i from hs.2)
  have hc := h b x hb hu
  change f b.i x = (f b.j ((Z₁).arrow b x)).compContinuousLinearMap
    (fderiv ℝ ((Z₁).arrow b) x) at hc
  rw [hi,hj,he.self_of_nhds,he.fderiv_eq] at hc
  exact hc

theorem scalar_compatible (N : Scalar hr₁ 0) (H : Height hr₁) :
    CompatibleOn (Y₀) (interior hr) (N.metrics.curvature 0) := by
  apply small_compatible
  intro e x hx hs
  have ht : (Z₁).arrow e x ∈ smoothOpen hr₁ ((Z₁).target e) := (smooth_arrow hr₁ e hx).mp hs
  let G := N.metrics.gauge 0 H
  obtain ⟨j,hu,hv⟩ := ((G.regular_eq 0 _ hs).and (G.regular_eq 0 _ ht)).exists
  rw [← N.metrics.limit_eq 0 H _ hs,← N.metrics.limit_eq 0 H _ ht,← hu,← hv]
  exact (Physical.regular hr₁ 0 (G.truncate j)).val.property.2.2 e x hx

theorem regularPart_compatible (N : Scalar hr₁ 0) (H : Height hr₁) (t : Fin n) (a ε : ℝ) :
    CompatibleOn (Y₀) (interior hr) (regularPart hr N t a ε) := by
  intro e x hx hs
  simp only [regularPart,Pi.add_apply,Pi.smul_apply]
  rw [scalar_compatible hr N H e x hx hs,
    (localized hr t ε).curvature.property.2.2 e x hx]
  rfl

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
