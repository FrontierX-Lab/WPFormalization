import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeBounded
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakOpen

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

def regularPart (N : Scalar hr₁ 0) (t : Fin n) (a ε : ℝ) (i : J₀) : V → Alt d₀ 2 :=
  N.metrics.curvature 0 i + (-a) • (localized hr t ε).curvature.val i

def interior (i : J₀) : Set V := (Y₀).chart i ∩ smoothOpen hr₁ i


theorem interior_open (i : J₀) : IsOpen (interior hr i) :=
  ((Y₀).chartOpen i).inter (smooth_open hr₁ i)

theorem interior_on_arrow (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e) :
    x ∈ interior hr ((Y₀).source e) ↔ (Y₀).arrow e x ∈ interior hr ((Y₀).target e) := by
  obtain ⟨b,hi,hj,hb,he⟩ := source_arrow hr e hx
  have h₁ := smooth_arrow hr₁ b hb
  change x ∈ smoothOpen hr₁ b.i ↔ (Z₁).arrow b x ∈ smoothOpen hr₁ b.j at h₁
  rw [hi,hj,he.self_of_nhds] at h₁
  exact ⟨fun h => ⟨(Y₀).mapsTo e hx,h₁.mp h.2⟩,fun h => ⟨(Y₀).overlapSub e hx,h₁.mpr h.2⟩⟩

theorem scalar_closed (N : Scalar hr₁ 0) (i : J₀) {x : V} (hx : x ∈ smoothOpen hr₁ i) :
    Differentials (N.metrics.curvature 0 i) 0 x := by
  let f := N.metrics.connections.potential 0
  have hs := (smooth_open hr₁ i).eventually_mem hx
  have ht : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (f.form i) y :=
    hs.mono fun _ hy => (f.smooth i).contDiffAt ((smooth_open hr₁ i).mem_nhds hy)
  refine (Differentials.smoothAt ht).closed.congr ?_ .rfl
  exact hs.mono fun _ hy => (N.metrics.connections.derivative 0 i hy).symm

theorem regularPart_closed (N : Scalar hr₁ 0) (t : Fin n) (a ε : ℝ) (i : J₀)
    {x : V} (hx : x ∈ interior hr i) :
    Differentials (regularPart hr N t a ε i) 0 x := by
  have h := (scalar_closed hr N i hx.2).add (residue_weak hr t (-a) ε i hx.1 hx.2).closed
  rw [add_zero] at h
  exact h

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
