import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreCancellation

/-! The genuine relative metric has precisely a log-log singularity at every old marking. -/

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

theorem ratio_cusp (j : Fin n) (hp : D.disk.point 0 = C.prestable.marks j) :
    ∃ L, Tendsto (fun z => fibreRatio μ D U z - 2 * Real.log (Real.log ‖z‖))
      (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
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
  have hn := jet_at_mark D.disk q j hp hq t ht
  obtain ⟨u, hu, hu', he⟩ := D.scalar_order q D₀ (atlas hr) (atlas hr₁) hq
  have he' : D.scalar q =ᶠ[𝓝 0] fun z => u z * z := by
    simpa only [ite_eq_left (show ∃ j, D.disk.point 0 = C.prestable.marks j from ⟨j,hp⟩),
      pow_one] using he
  have hh := mul_ne_zero hn hu'
  have hd := ((norm_square (hf.div (ha.mul hu) hh)).log
      (Complex.normSq_pos.mpr (div_ne_zero ht hh)).ne').continuousAt
  have hm := ((log_smooth μ (D.lands 0)).comp 0
    ((D.analytic 0 hc).contDiffAt.restrict_scalars ℝ)).continuousAt
  have hg := cusp_correction (hyperbolic_cusp hr U D.disk h₀ j hp)
  refine ⟨_, (((hd.sub hm).tendsto.mono_left nhdsWithin_le_nhds).sub hg).congr' ?_⟩
  have hs : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ Metric.ball 0 D.disk.r :=
    Metric.ball_mem_nhds (0 : ℂ) D.disk.pos
  have hl := hs.and ((D.disk.on_open hc hq).and ((hf.continuousAt.eventually_ne ht).and
    (he'.and ((ha.mul hu).continuousAt.eventually_ne hh))))
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw'
  obtain ⟨hw, hw₁, hw₂, hw₃, hw₄⟩ := hw
  have ho := fun (i : Fin n) (e : D.disk.point w = C.prestable.marks i) =>
    hw' (D.isolated _ (Metric.ball_subset_closedBall hw) _ e)
  have h := (patch_formula D U q hw ho hw₁ t hw₂).2
  rw [hw₃, ← mul_assoc] at h
  rw [fibreRatio, h]
  exact (cancel_cusp _ _ _ _ _ hw₂ hw₄ hw').symm

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
