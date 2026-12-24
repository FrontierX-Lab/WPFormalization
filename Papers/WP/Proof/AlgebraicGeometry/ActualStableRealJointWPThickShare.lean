import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickLogBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickKernel

/-! Distribute an integrable function on the affine chart over the fibre partition. -/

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
variable (U : UniformizesCurves hr)


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Tail
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable {h : 2 < 2 * 0 + n} (V₀ : UniformizesCurves h)
    (C : StableMarkedCurveFamily k₀ 0 3) [Smooth C.prestable.projection]
    (s : unit k₀ ≅ markedCotangent C 0) (M : SourceMetric h)

local notation "Q₀" => source h
local notation "I₀" => Index (families (stable_succ h))
local notation "d₊" => WP.dimension 0 (n + 1)

open Sphere Metric WP.Geometry.ComponentStability
open scoped Manifold

variable (R : StableMarkedCurveFamily k₀ 0 n) [Smooth R.prestable.projection]


variable (E : Surface h R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₃ C)
    {a b : Fin n} (ha : E (Surface.marked h a) = loc h₃ C false 0)
    (hb : E (Surface.marked h b) = loc h₃ C true 0)
    (D : Disk R.prestable.projection)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r)
    (ho : ∀ j, D.point z ≠ R.prestable.marks j)


namespace Cylinder

variable (S : Forget.Fibre.System (forget h) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
local notation "L" z:max => Diffeomorph.symm E (loc h₃ C false z)


def share (w : ℂ) : ℝ :=
  (Dₖ).cutoff (L w).point / S.total (L w).point

theorem share_nonneg (w : ℂ) : 0 ≤ share C R E S k w :=
  div_nonneg ((Dₖ).cutoff_nonneg _) (S.total_pos (L w).ground).le

theorem share_unity (w : ℂ) : ∑ j, share C R E S j w = 1 := by
  unfold share
  rw [← Finset.sum_div]
  exact div_self (S.total_pos (L w).ground).ne'

theorem share_continuous : Continuous (share C R E S k) := by
  let _ := R.prestable.proper
  suffices ht : ∀ j, Continuous (fun w => (S.disk j).cutoff (L w).point) from
    (ht k).div (continuous_finsetSum _ fun j _ => ht j) fun z =>
      (S.total_pos (L z).ground).ne'
  intro j
  rw [continuous_iff_continuousAt]
  intro w
  obtain ⟨B,hB⟩ := covered h R (L w)
  let T := diskChart h R B
  have hd : L w ∈ T.source := hB
  have hf : T (L w) ∈ ball (0 : ℂ) B.r := T.map_source hd
  have he := E.symm.continuous.comp (loc_analytic h₃ C false).continuous
  have hh := (((B.cutoff_smooth (S.disk j) hf).continuousAt.comp
    (T.continuousAt hd)).comp E.symm.continuous.continuousAt).comp
      (loc_analytic h₃ C false w).continuousAt
  apply hh.congr
  filter_upwards [(he.continuousAt (x := w)).eventually (T.open_source.eventually_mem hd)]
    with z hz
  exact congrArg (S.disk j).cutoff (coordinate_spec h B (x := L z) hz).2

theorem share_integrable (a₀ : ℝ) :
    Integrable (fun w => share C R E S k w * Cylinder.kernel a₀ w) := by
  refine (kernel_integrable a₀).mono'
    ((share_continuous C R E S k).aestronglyMeasurable.mul
      (kernel_integrable a₀).aestronglyMeasurable) ?_
  filter_upwards with w
  have h₁ := kernel_nonneg a₀ w
  have h₂ : share C R E S k w ≤ 1 := by
    rw [← share_unity C R E S w]
    exact Finset.single_le_sum (fun j _ => share_nonneg C R E S j w) (Finset.mem_univ _)
  change ‖share C R E S k w * Cylinder.kernel a₀ w‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (share_nonneg C R E S k w) h₁)]
  exact mul_le_of_le_one_left h₁ h₂

end Cylinder

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
