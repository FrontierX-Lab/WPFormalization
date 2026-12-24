import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighFirstIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighFirstScale

/-! The slow annulus absorbs all derivatives of the faster cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (G : CrossWeight hr)

local notation "W₂" => heightWeight (hr := hr)

open Physical.Surgery

set_option maxHeartbeats 900000 in
-- Use a common bound for the slow derivatives and the fast test weight.
theorem high_band_majorant (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (ε : ℝ) (p q : ℕ) (hd : p < d₀) (l : b₀) :
    ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ y ∈ interior hr (i₀ l), ∀ s : ℝ, 0 < s → s < δ →
        ‖K.orderBandDefect ε p s l y‖ ≤ s ^ (2 * (q + 1) + 1) * b y := by
  choose δ b hd' hi hb hu using fun j : Fin (p + 1) =>
    K.order_remainder_majorant hK hN ε l j.val
      (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hd) (2 * (q + 1) + p)
  choose A ha hA using fun j : Fin (p + 1) => order_rise_cost (p + 1 - j.val)
  have hδ : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, s < δ j / 3 :=
    eventually_all.mpr fun j => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by have := hd' j; positivity))
  obtain ⟨a₀,ha₀,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hδ
  let c := fun j : Fin (p + 1) => 3 ^ (2 * (q + 1) + 1) * (‖orderFactor j.val‖ * A j)
  have hn (y : V) : 0 ≤ ∑ j, c j * b j y :=
    Finset.sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (ha j))) (hb j y)
  refine ⟨a₀,fun y => ∑ j, c j * b j y,ha₀,
    integrable_finsetSum _ fun j _ => (hi j).const_mul _,hn,?_⟩
  intro y hy s hs hs'
  let m := K.moment (i₀ l) y
  by_cases hg : m ∈ Set.Ioo (s / 2) (3 * s)
  · rw [K.order_band_expand hd, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hm : 0 < m := (half_pos hs).trans hg.1
    have h1 : m ≤ 1 := (pairMoment_bounds 0 t.succ (K.projection (i₀ l) y)).2
    have hu' := hu j y hy hm (hg.2.trans
      ((lt_div_iff₀' (by norm_num : (0 : ℝ) < 3)).mp (hsmall ⟨hs,hs'⟩ j)))
    let d := iteratedDeriv (p + 1 - j.val) (rise s) m
    have hv : ‖d‖ * m ^ (p + 1) ≤ A j :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hm.le h1
        (show p + 1 - j.val ≤ p + 1 by omega)) (norm_nonneg d)).trans (hA j s m hs hg)
    rw [norm_mul, norm_mul]
    exact high_band_cost p q hs hm hg.2.le (norm_nonneg _) (norm_nonneg _) (hb j y) hv hu'
  rw [K.order_band_off hd ε hs l y hg,norm_zero]
  exact mul_nonneg (pow_nonneg hs.le _) (hn y)

theorem weighted_high_band_bound (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (H : Height hr₁) (p q : ℕ) (hd : p < d₀) (ε : ℝ)
    (τ : Equiv.Perm (Fin (n + 1))) (u : Fin n) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ G : CrossWeight hr,
      (∀ i, G.value i = iteratedDeriv (q + 1) (rise (s ^ 2)) ∘ K.otherMoment τ u i) →
      ∀ R, ‖K.highBandIntegral G H p ε s R‖ ≤ s * C := by
  obtain ⟨A,hA,hg⟩ := high_profile (q + 1)
  choose δ b hδ hi hp hbound using K.high_band_majorant hK hN ε p q hd
  refine ⟨A * ∑ l, ∫ y, b l y, ?_⟩
  have hδ' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ l, s < δ l :=
    eventually_all.mpr fun l => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hδ l))
  filter_upwards [self_mem_nhdsWithin,hδ'] with s hs hsδ G hG R
  change 0 < s at hs
  rw [highBandIntegral, ← mul_assoc, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi l).const_mul (s * A)) ?_
  filter_upwards [small_full hr l] with y hy
  have hp' := hp l y
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · rw [K.order_band_weight_zero hd ε s l y hw, mul_zero, mul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hs.le hA) hp'
  obtain ⟨hu,hv⟩ := height_bound (hr := hr) H R (i₀ l) y
  rw [norm_mul,Real.norm_of_nonneg hu]
  refine (mul_le_of_le_one_left (norm_nonneg _) hv).trans ?_
  rw [norm_mul]
  have he : ‖G.value (i₀ l) y‖ * s ^ (2 * (q + 1)) ≤ A := by
    rw [hG, Function.comp_apply]
    rw [pow_mul]
    exact hg _ _ (pow_pos hs 2)
  calc
    _ ≤ ‖G.value (i₀ l) y‖ * (s ^ (2 * (q + 1) + 1) * b l y) :=
      mul_le_mul_of_nonneg_left (hbound l y (hy hw) s hs (hsδ l)) (norm_nonneg _)
    _ = s * (‖G.value (i₀ l) y‖ * s ^ (2 * (q + 1))) * b l y := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hs.le) hp'

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
