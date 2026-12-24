import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighRate

/-! Uniform bounds on the sum of all projected terms with the factorial weights. -/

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

variable (E : FixedClosed hr) (p q : ℕ)

theorem high_majorant (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hd : q < d₁) (ε : ℝ) (l : b₀) :
    ∃ B : V → ℝ, Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ interior hr (i₀ l),
        ‖K.highError E p q ε s l y‖ ≤ s * B y := by
  choose B hi hn hh using fun j : Fin (q + 1) =>
    K.high_rate E p hc hK hN ε l j (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hd) (q - j.val)
  refine ⟨fun y => ∑ j : Fin (q + 1), ‖orderFactor j‖ * B j y,
    integrable_finsetSum _ fun j _ => (hi j).const_mul _,
    fun y => Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hn j y),?_⟩
  filter_upwards [eventually_all.mpr hh] with s h y hy
  rw [high_split,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_assoc,norm_mul,mul_left_comm s]
  exact mul_le_mul_of_nonneg_left (h j y hy) (norm_nonneg _)

theorem high_off (ε s : ℝ) (l : b₀) (y : V)
    (hw : ((V₀).normalized S₀ l).realWeight y = 0) : K.highError E p q ε s l y = 0 := by
  rw [high_split]
  simp only [highProjection,hw,zero_mul,mul_zero,Finset.sum_const_zero]

theorem high_norm (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hd : q < d₁) (ε : ℝ) (H : Height hr₁) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (R : ℝ) (W : CrossWeight hr),
      (∀ i y, ‖W.value i y‖ ≤ 1) →
      ‖∑ l, ∫ y, heightWeight (hr := hr) H R (i₀ l) y *
        (W.value (i₀ l) y * K.highError E p q ε r l y)‖ ≤ r * C := by
  choose B hB hn h₀ using K.high_majorant E p q hc hK hN hd ε
  refine ⟨∑ l, ∫ y, B l y,?_⟩
  filter_upwards [eventually_all.mpr h₀,self_mem_nhdsWithin] with r h hr' R W hW
  change 0 < r at hr'
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hB l).const_mul r) ?_
  filter_upwards [small_full hr l] with y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · rw [K.high_off E p q ε r l y hw,mul_zero,mul_zero,norm_zero]
    exact mul_nonneg hr'.le (hn l y)
  obtain ⟨hu,hu'⟩ := height_bound (hr := hr) H R (i₀ l) y
  rw [norm_mul,Real.norm_of_nonneg hu,norm_mul]
  refine (mul_le_of_le_one_left (by positivity) hu').trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hW _ _)).trans (h l y (hy hw)))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
