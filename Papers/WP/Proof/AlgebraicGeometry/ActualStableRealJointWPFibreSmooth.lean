import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreBranches

/-! Smooth local developing branches suffice for the genuine upper Hermitian metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

open Surface
variable (U : Surface.UniformizesCurves hr)
local notation "Q₁" => domains hr₁
local notation "Y₁" i:max z:max => Pieces.curve (Q₁) i z


def DevelopingCharts : Prop :=
  ∀ i, ∀ z ∈ valid hr₁ i, ∃ b : Model d₁ × ℂ → ℂ, ∀ᶠ w in 𝓝 z,
    ContDiffAt ℝ ∞ b (w, 0) ∧ DevelopsAt hr i w (fun u => b (w, u))

theorem square_smooth (hd : DevelopingCharts hr) (i : J₁) :
    ContDiffOn ℝ ∞ (hyperbolicSquare hr U i) (valid hr₁ i) := by
  intro z hz
  obtain ⟨b, hb⟩ := hd i z hz
  let c := fun w : Model d₁ => (w, (0 : ℂ))
  have hc : ContDiffAt ℝ ∞ c z := contDiffAt_id.prodMk contDiffAt_const
  have he := develops_value hr U i z b hb.self_of_nhds.1 hb.self_of_nhds.2
  have hl : ContDiffAt ℝ ∞ (poincareLog b) (c z) := he.1.smooth
  have hs : ContDiffAt ℝ ∞ (fun w => 1 / (2 * Real.exp (poincareLog b (c w)))) z :=
    contDiffAt_const.div
      (contDiffAt_const.mul (hl.comp z hc).exp) (by positivity)
  apply ContDiffAt.contDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [hb] with w hw
  exact (develops_value hr U i w b hw.1 hw.2).2

def developedMetric (hd : DevelopingCharts hr) : InteriorSource hr :=
  hyperbolicMetric hr U (square_smooth hr U hd)

def sphereMetric (h : 2 < 2 * 0 + n) (hd : DevelopingCharts h) : InteriorSource h :=
  developedMetric h (genusZero_uniformizes h) hd

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
