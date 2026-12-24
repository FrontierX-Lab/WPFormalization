import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceOrdinary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceExcision
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafNativeKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneBound

/-! Integrate the actual hyperbolic kernel across moving sections. -/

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
variable (U : UniformizesCurves hr) (hx : x ∈ smoothOpen hr i)
    (T : Forget.Fibre.System (forget hr) ((domains hr).curve i (complexify _ x)))

theorem native_patch_smooth
    (hN : ∀ b t, t ∈ valid hr₁ b → N.normSq b t = hyperbolicSquare hr U b t) (k : Fin T.size) :
    Slice.SmoothIntegral (c₀ x) (weightedKernel μ N hx T k) := by
  let _ := hx.2
  have hd := weight_smooth hx T k
  have hk := (T.motion (comparisons hr) hx.1 (dimension_succ hr)
    (atlas hr) (atlas (stable_succ hr))).compact k k
  by_cases hm : ∃ t, (T.disk k).point 0 = ((domains hr).curve i (c₀ x)).prestable.marks t
  · obtain ⟨t, ht⟩ := hm
    obtain ⟨σ, R, ha, hz, _, _, hR, hi⟩ := native_kernel N U hx.1 T k hN μ t ht
    exact Slice.punctured (f := sliceKernel μ N (T.patch k).i
      ((T.patch k).sheet (comparisons hr) hx.1 (dimension_succ hr)
        (atlas hr) (atlas (stable_succ hr))))
      (ha.eventually_analyticAt.mono fun _ h => h.contDiffAt.restrict_scalars ℝ)
      hz hR hd hk
      (fun _ hn => ordinary_smooth μ N hx T k (fun _ => Or.inr hn)) hi
  apply Slice.regular
  · exact HasCompactSupport.mul_right hk
  intro z
  apply ordinary_smooth
  intro t
  by_cases h : z = 0
  · subst z
    exact Or.inl (fun hc => hm ⟨t, hc⟩)
  exact Or.inr h

open Extension

include hx in
theorem native_value_smooth
    (hN : ∀ b t, t ∈ valid hr₁ b → N.normSq b t = hyperbolicSquare hr U b t)
    (hf : FlatAtSites hr (forget hr).nodeLocus μ) :
    ContDiffAt ℝ ∞ (interiorValue μ N hW i) x := by
  rcases Nat.eq_zero_or_pos d₀ with hd|hd
  · have he (y : V) : y = x := by
      funext j
      have hj : j.val < 2 * WP.dimension g n := j.isLt
      omega
    have hc : ContDiffAt ℝ ∞ (fun _ : V => interiorValue μ N hW i x) x := contDiffAt_const
    exact hc.congr_of_eventuallyEq
      (Eventually.of_forall fun y => congrArg (interiorValue μ N hW i) (he y))
  let _ := hx.2
  obtain ⟨S⟩ := disk_system hr ((domains hr).curve i (c₀ x))
  obtain ⟨f, h, he⟩ := deligneValue_germ μ hW hd hf i hx.1
  have hu := native_patch_smooth μ N U hx S hN
  refine smooth_from_fixed μ N hW hx S U hN (h.congr_of_eventuallyEq ?_)
    (fun k => (hu k).1) (fun k => (hu k).2)
  filter_upwards [he, (smooth_open hr i).eventually_mem hx] with y he' hy
  exact he' hy

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
