import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceOrdinary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceExcision
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneBound

/-! Integrate the actual marked four-point kernel across moving sections. -/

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


open Surface Surface.Sphere
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "c₄" => complexify (WP.dimension 0 4)

variable (m : SourceMetric h₄) {j : Index (families h₄)} {v : RealModel (WP.dimension 0 4)}
    (hv : v ∈ smoothOpen h₄ j)
    (T : Forget.Fibre.System (forget h₄) ((domains h₄).curve j (complexify _ v)))

theorem four_patch_smooth (k : Fin T.size) :
    Slice.SmoothIntegral (c₄ v) (weightedKernel m fourMetric hv T k) := by
  let _ := hv.2
  have hd := weight_smooth hv T k
  have hk := (T.motion (comparisons h₄) hv.1 (dimension_succ h₄)
    (atlas h₄) (atlas (stable_succ h₄))).compact k k
  by_cases hm : ∃ t, (T.disk k).point 0 = ((domains h₄).curve j (c₄ v)).prestable.marks t
  · obtain ⟨t, ht⟩ := hm
    obtain ⟨σ, R, ha, hz, _, _, hR, hi⟩ := fourth_kernel hv.1 T k m t ht
    exact Slice.punctured (f := sliceKernel m fourMetric (T.patch k).i
      ((T.patch k).sheet (comparisons h₄) hv.1 (dimension_succ h₄)
        (atlas h₄) (atlas (stable_succ h₄))))
      (ha.eventually_analyticAt.mono fun _ h => h.contDiffAt.restrict_scalars ℝ)
      hz hR hd hk
      (fun _ hn => ordinary_smooth m fourMetric hv T k (fun _ => Or.inr hn)) hi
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

variable {W₄ : NormalWindows (frames h₄)} (hW₄ : AdaptedWindows W₄)

include hv in
theorem four_value_smooth (hf : FlatAtSites h₄ (forget h₄).nodeLocus m) :
    ContDiffAt ℝ ∞ (interiorValue m fourMetric hW₄ j) v := by
  let _ := hv.2
  obtain ⟨S⟩ := disk_system h₄ ((domains h₄).curve j (c₄ v))
  obtain ⟨f, h, he⟩ := deligneValue_germ m hW₄ (by decide) hf j hv.1
  have hu := four_patch_smooth m hv S
  refine smooth_from_fixed m fourMetric hW₄ hv S (genusZero_uniformizes h₄)
    (fun _ _ _ => rfl) (h.congr_of_eventuallyEq ?_) (fun k => (hu k).1) (fun k => (hu k).2)
  filter_upwards [he, (smooth_open h₄ j).eventually_mem hv] with x he' hx
  exact he' hx

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
