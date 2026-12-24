import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSubtract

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


theorem small_height (H : Height hr₁) (e : Arrow S₀) (x : V)
    (hx : x ∈ (Y₀).overlap e) (hs : x ∈ interior hr ((Y₀).source e)) :
    H.value ((Y₀).source e) x = H.value ((Y₀).target e) ((Y₀).arrow e x) := by
  obtain ⟨b,hi,hj,hb,he⟩ := source_arrow hr e hx
  have hu : x ∈ smoothOpen hr₁ b.i := hi.symm ▸ (show x ∈ smoothOpen hr₁ e.i from hs.2)
  have hc := H.invariant b x hb hu
  change H.value b.i x = H.value b.j ((Z₁).arrow b x) at hc
  rw [hi,hj,he.self_of_nhds] at hc
  exact hc

theorem small_diverges (H : Height hr₁) (i : J₀) (x : V) (hx : x ∈ (Y₀).chart i)
    (hs : x ∉ interior hr i) (t : ℝ) :
    ∀ᶠ y in 𝓝 x, y ∈ interior hr i → t ≤ H.value i y := by
  have h : x ∉ smoothOpen hr₁ i := fun he => hs ⟨hx,he⟩
  filter_upwards [H.diverges i x (source_domain hr i hx) h t] with y hy h' using hy h'.2

theorem small_full (b : Fin (finite hr).choose) :
    ∀ᵐ x, ((V₀).normalized S₀ b).realWeight x ≠ 0 →
      x ∈ interior hr ((V₀).piece b).target := by
  let w := (fullCover hr).normalized R₁ b
  filter_upwards [smooth_full hr₁ w] with x hx h
  have hw : w.realWeight x ≠ 0 := (full_weight hr b x).symm ▸ h
  exact ⟨((V₀).piece b).inside (w.supportReal hw),(hx (w.supportReal hw)).2⟩

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
