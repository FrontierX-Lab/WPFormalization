import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreFinite

/-! A holomorphic nowhere-zero factor expressing the genuine norm at a disk centre. -/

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

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable {C : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
    [Smooth C.prestable.projection] (D : Patch (forget hr) C)
    (U : UniformizesCurves hr) {z : ℂ}
local notation "A" => Deligne.Adjunction.atlas C
local notation "W'" q:max => ActualRelativeCanonicalModuleFrame.originalOpen ((A) q)
local notation "Q₁" => domains hr₁
local notation "sq" => hyperbolicSquare hr U D.i ∘ D.a

def areaFrame (z : ℂ) : Prop :=
  ∃ c : ℂ → ℂ, AnalyticAt ℂ c z ∧ c z ≠ 0 ∧ ∀ᶠ w in 𝓝 z,
    (sq) w = Complex.normSq (c w) / (2 * Real.exp (hyperbolicLog hr U D.disk w))


theorem centre_frame (ho : ∀ j, D.disk.point 0 ≠ C.prestable.marks j) :
    areaFrame D U 0 := by
  let q := D.disk.point 0 (IsLocalRing.closedPoint ℂ)
  have hq : ⊤ ≤ D.disk.point 0 ⁻¹ᵁ (W' q) := by
    intro y _
    rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
    exact ((A) q).originalOpen_mem
  have h₀ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) D.disk.r := Metric.mem_ball_self D.disk.pos
  have hc := Metric.ball_subset_closedBall h₀
  let _ : IsAffine (W' q) := ((A) q).originalOpen_isAffine
  obtain ⟨t, ht⟩ := D.disk.read_tangent hc hq
  have hf := (D.disk.analytic_readOn t hc hq).deriv
  have ha := D.disk.analytic_readOn (jetFunction (C := C) q t) hc hq
  obtain ⟨H⟩ := D.presentation q hq
  have hs := (Patch.Presentation.analytic_deriv D q H D₀ (atlas hr) (atlas hr₁)).1
  have hn := (patch_formula D U q h₀ ho hq t ht).1
  refine ⟨_, hf.div (ha.mul hs) hn, div_ne_zero ht hn, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) D.disk.pos, D.disk.on_open hc hq,
    hf.continuousAt.eventually_ne ht] with w hw h hw'
  exact (patch_formula D U q hw (fun j he =>
    ho j (by rwa [← D.isolated w (Metric.ball_subset_closedBall hw) j he])) h t hw').2

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
