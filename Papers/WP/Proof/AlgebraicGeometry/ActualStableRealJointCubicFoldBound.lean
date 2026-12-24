import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldRate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldSplit

/-! The two projection errors are uniformly integrable with a linear rate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

open Physical.Weak Forget.Descent WP.External.TopPairing
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y

variable (E : FixedClosed hr)

theorem fold_norm (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hd : 1 < d₁) (ε : ℝ) (H : Height hr₁) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (R : ℝ) (W : CrossWeight hr),
      (∀ i y, ‖W.value i y‖ ≤ 1) →
      ‖∑ l, ∫ y, heightWeight (hr := hr) H R (i₀ l) y *
        (W.value (i₀ l) y * K.foldError E ε r l y)‖ ≤ r * C := by
  choose B hB hn h₀ using fun l => K.projected_rate E hc hK hN ε l 0
    (zero_lt_one.trans hd) 1 le_rfl
  choose D hD hm h₁ using fun l => K.projected_rate E hc hK hN ε l 1 hd 0 zero_le_one
  refine ⟨∑ l, ∫ y, (B l y + D l y),?_⟩
  filter_upwards [eventually_all.mpr h₀,eventually_all.mpr h₁,self_mem_nhdsWithin]
    with r h h' hr' R W hW
  change 0 < r at hr'
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hB l).add (hD l)).const_mul r) ?_
  filter_upwards [small_full hr l] with y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · rw [K.fold_off E ε r l y hw,mul_zero,mul_zero,norm_zero]
    exact mul_nonneg hr'.le (add_nonneg (hn l y) (hm l y))
  obtain ⟨hu,hu'⟩ := height_bound (hr := hr) H R (i₀ l) y
  rw [norm_mul,Real.norm_of_nonneg hu,norm_mul,mul_add]
  refine (mul_le_of_le_one_left (by positivity) hu').trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hW _ _)).trans ?_)
  rw [K.fold_split]
  exact (norm_sub_le _ _).trans (add_le_add (h l y (hy hw)) (h' l y (hy hw)))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
