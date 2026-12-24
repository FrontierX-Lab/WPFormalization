import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoRate

/-! The entire transverse Stokes error is O(s), uniformly in the height truncation. -/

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

variable {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (τ : Equiv.Perm (Fin (n + 1)))

theorem pair_bend_control (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (H : Height hr₁) (hd : 1 < d₁) (ε : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hs : 0 < s) (hv : 3 * s ^ 2 ≤ b / 4),
      let G := K.secondRise L hK hL τ (pow_pos hs 2) hv
      ∀ R, ‖K.jointBendIntegral G H ε s R‖ ≤ s * C := by
  choose B hi hn ht using K.pair_rate L τ hK hN hL hM hd ε
  refine ⟨∑ l, ∫ y, B l y,?_⟩
  filter_upwards [eventually_all.mpr ht] with s h hs hv G R
  rw [jointBendIntegral,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi l).const_mul s) ?_
  filter_upwards [small_full hr l] with y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [jointBend,hw,zero_mul,mul_zero,Finset.sum_const_zero,norm_zero]
    exact mul_nonneg hs.le (hn l y)
  obtain ⟨hu,hu'⟩ := height_bound (hr := hr) H R (i₀ l) y
  rw [norm_mul,Real.norm_of_nonneg hu]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu').trans (h l hs hv y (hy hw))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
