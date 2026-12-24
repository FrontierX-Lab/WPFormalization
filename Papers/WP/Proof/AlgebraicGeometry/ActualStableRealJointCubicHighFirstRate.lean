import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighFirstBound

/-! Integrable domination of the fast derivative contribution, uniformly in height. -/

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

set_option maxHeartbeats 1300000 in
-- Sum the normalized Stokes coefficients against their individual envelopes.
theorem pair_high_rate (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (p q : ℕ) (hd : p < d₁) (ε : ℝ) (l : b₀) :
    ∃ B : V → ℝ, Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hs : 0 < s) (hv : 3 * s ^ 2 ≤ b / 4),
        let G := K.highRise L τ hK hL q (pow_pos hs 2) hv
        ∀ y ∈ interior hr (i₀ l), ‖K.highBend G p ε s l y‖ ≤ s * B y := by
  choose B hi hn ht using fun j : Fin (p + 1) =>
    K.pair_high_bend_bound L τ hK hN hL hM ε j.val (q + p + 1) (by omega) l
  choose A ha hA using fun j : Fin (p + 1) => high_pair_cost p q (p - j.val) (by omega)
  let c := fun j : Fin (p + 1) => ‖orderWeight j.val‖ * A j
  have hc (j : Fin (p + 1)) : 0 ≤ c j := mul_nonneg (norm_nonneg _) (ha j)
  refine ⟨fun y => ∑ j, c j * B j y,integrable_finsetSum _ fun j _ => (hi j).const_mul _,
    fun y => Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (hn j y),?_⟩
  filter_upwards [eventually_all.mpr ht,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hB hs' hs hv G y hy
  change s < 1 at hs'
  unfold G
  rw [K.high_transverse_expand L τ hK hL p q ε hs hv l hy,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  let m := K.otherMoment τ u (i₀ l) y
  let x := K.moment (i₀ l) y
  have hnn : 0 ≤ s * (c j * B j y) := mul_nonneg hs.le (mul_nonneg (hc j) (hn j y))
  by_cases h : m ∈ Ioo (s ^ 2 / 2) (3 * s ^ 2)
  · by_cases hx : s / 2 ≤ x
    · have hm := hB j y hy (lt_trans (by positivity) h.1) h.2.le hx
      rw [norm_mul,norm_mul,norm_mul]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
      have hq := hA j s x m (B j y) hs hs'.le h (hn j y)
      apply le_trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
      unfold c
      exact le_of_eq (by ring)
    obtain ⟨_,_,hz,_⟩ := cross_rise_profile hs
      (le_refl (3*s) |>.trans (show 3*s ≤ (12*s)/4 by linarith)) (p-j.val)
    rw [hz x (not_le.mp hx).le,zero_mul,mul_zero,norm_zero]
    exact hnn
  rw [order_rise_off (pow_pos hs 2) h (q + 1),zero_mul,mul_zero,mul_zero,norm_zero]
  exact hnn

theorem pair_high_bend_control (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (H : Height hr₁) (p q : ℕ) (hd : p < d₁) (ε : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hs : 0 < s) (hv : 3 * s ^ 2 ≤ b / 4),
      let G := K.highRise L τ hK hL q (pow_pos hs 2) hv
      ∀ R, ‖K.highBendIntegral G H p ε s R‖ ≤ s * C := by
  choose B hi hn ht using K.pair_high_rate L τ hK hN hL hM p q hd ε
  refine ⟨∑ l, ∫ y, B l y,?_⟩
  filter_upwards [eventually_all.mpr ht] with s h hs hv G R
  rw [highBendIntegral,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi l).const_mul s) ?_
  filter_upwards [small_full hr l] with y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [highBend,hw,zero_mul,mul_zero,Finset.sum_const_zero,norm_zero]
    exact mul_nonneg hs.le (hn l y)
  obtain ⟨hu,hu'⟩ := height_bound (hr := hr) H R (i₀ l) y
  rw [norm_mul,Real.norm_of_nonneg hu]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu').trans (h l hs hv y (hy hw))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
