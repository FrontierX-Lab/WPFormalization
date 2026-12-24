import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakShell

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


def totalDensity (F : J₀ → V → Alt d₀ 2) :=
  ∑ b, ∫ x, ((V₀).normalized S₀ b).realWeight x * liouville (F ((V₀).piece b).target x)

def finiteDensity (F : J₀ → V → Alt d₀ 2) : Prop :=
  ∀ b, Integrable (fun x => ((V₀).normalized S₀ b).realWeight x *
    liouville (F ((V₀).piece b).target x))

def edgeIntegral (H : Height hr₁) (Q : J₀ → V → Alt d₀ 2) (η : J₀ → V → Alt d₀ 1)
    (A : J₀ → V → Alt d₀ 2) (j : ℕ) :=
  ∑ b, ∫ x, ((V₀).normalized S₀ b).realWeight x *
    shell (interior hr ((V₀).piece b).target) (H.value ((V₀).piece b).target)
      (Q ((V₀).piece b).target) (η ((V₀).piece b).target) (A ((V₀).piece b).target) j x

theorem edge_limit (N : Scalar hr₁ 0) (H : Height hr₁) (hb : BoundedChart hr N H)
    (t : Fin n) (a ε : ℝ) (η : J₀ → V → Alt d₀ 1) (A : J₀ → V → Alt d₀ 2)
    (hp : WeakPair hr η A) (hi : finiteDensity hr (regularPart hr N t a ε + A)) :
    Tendsto (edgeIntegral hr H (regularPart hr N t a ε) η A) atTop
      (𝓝 (capVolume hr t 0 a - totalDensity hr (regularPart hr N t a ε + A))) := by
  rw [← regularPart_mass hr N H hb t a ε]
  exact (shell_limit (Y₀) (FiniteCover.tracePartition S₀ V₀) (FiniteCover.exchange S₀ V₀ V₀)
    (interior hr) (interior_on_arrow hr) (regularPart hr N t a ε) η A
    (fun i _ hx => regularPart_closed hr N t a ε i hx) hp.2.2
    (regularPart_compatible hr N H t a ε) hp.1 hp.2.1 (interior_open hr) (small_full hr)
    H.value (fun i _ hx => ((H.smooth i).contDiffAt
      ((smooth_open hr₁ i).mem_nhds hx.2)).of_le (by simp))
    (small_diverges hr H) (small_height hr H) (regularPart_integrable hr N H hb t a ε) hi).2

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
