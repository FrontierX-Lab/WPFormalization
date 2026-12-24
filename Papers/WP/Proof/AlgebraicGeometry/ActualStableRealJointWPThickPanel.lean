import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickCell

/-! One cylinder envelope summed over all fibre disks. -/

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


open Moving.FibreIntegral
local notation "G" => flatRead C R E (Dₖ)

variable (t : ℝ)
def panel (z : ℂ) := (cell R S k).indicator
  (fun u => S.weight k k u * (Complex.normSq (deriv (G) u) * Cylinder.kernel t (G u))) z


theorem panel_nonneg (z : ℂ) : 0 ≤ panel C R E S k t z := by
  apply indicator_nonneg _ z
  intro u hu
  rw [S.weight_at k k hu.1]
  exact mul_nonneg (div_nonneg ((Dₖ).cutoff_nonneg _)
    (S.total_pos ((Dₖ).ground_eq (ball_subset_closedBall (cell_point R S k hu).1))).le)
    (mul_nonneg (Complex.normSq_nonneg _) (kernel_nonneg _ _))

include ha hb in
theorem panel_int :
    Integrable (panel C R E S k t) ∧
      (∫ z, panel C R E S k t z) ≤ ∫ w, share C R E S k w * Cylinder.kernel t w := by
  have hs := cell_measurable R S k
  let g := fun w => share C R E S k w * Cylinder.kernel t w
  obtain ⟨hi,hj⟩ := plane_bound hs (fun _ hz => (cell_chart C R E ha hb S k hz).1)
    (cell_injective C R E ha hb S k) (share_integrable C R E S k t)
    (fun w => mul_nonneg (share_nonneg C R E S k w) (kernel_nonneg _ _))
  have he : EqOn (fun z => Complex.normSq (deriv (G) z) * g (G z))
      (fun z => S.weight k k z * (Complex.normSq (deriv (G) z) *
         Cylinder.kernel t (G z))) (cell R S k) := by
    intro z hz
    dsimp only [g,share]
    rw [(cell_chart C R E ha hb S k hz).2,S.weight_at k k hz.1,mul_left_comm]
  refine ⟨(integrable_indicator_iff hs).mpr (hi.congr_fun he hs),?_⟩
  unfold panel
  rwa [integral_indicator hs,← setIntegral_congr_fun hs he]

include ha hb in
theorem panel_sum :
    (∑ k, ∫ z, panel C R E S k t z) ≤ 8 * π := by
  calc
    _ ≤ ∑ k, ∫ w, share C R E S k w * Cylinder.kernel t w :=
      Finset.sum_le_sum fun k _ => (panel_int C R E ha hb S k t).2
    _ = _ := by
      rw [← integral_finsetSum _ (fun j _ => share_integrable C R E S j t)]
      simp_rw [← Finset.sum_mul, share_unity, one_mul]
      exact kernel_integral t

end Cylinder

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
