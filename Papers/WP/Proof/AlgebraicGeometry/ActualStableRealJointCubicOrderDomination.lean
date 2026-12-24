import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderGlobal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderBand
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderRise

/-! The shrinking annulus has an integrable bound independent of its width. -/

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
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "hr₁" => stable_succ hr
local notation "W₂" => heightWeight (hr := hr)


open Physical.Surgery

theorem order_band_expand {N : ℕ} (hd : N < d₀) (ε s : ℝ) (l : b₀) (y : V) :
    K.orderBandDefect ε N s l y =
      ∑ j ∈ Finset.range (N + 1), orderFactor j *
        iteratedDeriv (N + 1 - j) (rise s) (K.moment (i₀ l) y) *
        K.orderGapAt ε l j y := by
  have h := K.height_order_telescope hd ε (rise s) l y (0 : V)
  dsimp only at h
  simp only [← orderGap_eq] at h
  exact h

theorem order_band_off {N : ℕ} (hd : N < d₀) (ε : ℝ) {s : ℝ} (hs : 0 < s)
    (l : b₀) (y : V) (hm : K.moment (i₀ l) y ∉ Set.Ioo (s / 2) (3 * s)) :
    K.orderBandDefect ε N s l y = 0 := by
  rw [K.order_band_expand hd]
  apply Finset.sum_eq_zero
  intro j hj
  have := Finset.mem_range.mp hj
  rw [show N + 1 - j = N - j + 1 by omega,order_rise_off hs hm,mul_zero,zero_mul]

theorem order_band_weight_zero {N : ℕ} (hd : N < d₀) (ε s : ℝ) (l : b₀) (y : V)
    (hw : ((V₀).normalized S₀ l).realWeight y = 0) : K.orderBandDefect ε N s l y = 0 := by
  rw [K.order_band_expand hd]
  simp only [orderGapAt,hw,zero_mul,mul_zero,Finset.sum_const_zero]

set_option maxHeartbeats 850000 in
-- Elaborating the weighted finite sum uses the chart and curvature definitions at each order.
theorem order_band_majorant (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (ε : ℝ) (N : ℕ) (hd : N < d₀) (l : b₀) :
    ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ y ∈ interior hr (i₀ l), ∀ s : ℝ, 0 < s → s < δ →
        ‖K.orderBandDefect ε N s l y‖ ≤ b y := by
  choose δ b hd' hi hb hu using fun j : Fin (N + 1) =>
    K.order_remainder_majorant hK hN ε l j.val
      (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hd) N
  choose A ha hA using fun j : Fin (N + 1) => order_rise_cost (N + 1 - j.val)
  have hδ : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, s < δ j / 3 :=
    eventually_all.mpr fun j => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by have := hd' j; positivity))
  obtain ⟨a₀,ha₀,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hδ
  let c := fun j : Fin (N + 1) => ‖orderFactor j.val‖ * A j
  have hn (y : V) : 0 ≤ ∑ j, c j * b j y :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (norm_nonneg _) (ha j)) (hb j y)
  refine ⟨a₀,fun y => ∑ j, c j * b j y,ha₀,
    integrable_finsetSum _ fun j _ => (hi j).const_mul _,hn,?_⟩
  intro y hy s hs hs'
  let m := K.moment (i₀ l) y
  by_cases hg : m ∈ Set.Ioo (s / 2) (3 * s)
  · rw [K.order_band_expand hd,← Fin.sum_univ_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hm : 0 < m := (half_pos hs).trans hg.1
    have h1 : m ≤ 1 := (pairMoment_bounds 0 t.succ (K.projection (i₀ l) y)).2
    have hu' := hu j y hy hm (hg.2.trans
      ((lt_div_iff₀' (by norm_num : (0 : ℝ) < 3)).mp (hsmall ⟨hs,hs'⟩ j)))
    let d := iteratedDeriv (N + 1 - j.val) (rise s) m
    have hv : ‖d‖ * m ^ (N + 2) ≤ A j :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hm.le h1
        (show N + 1 - j.val ≤ N + 2 by omega)) (norm_nonneg d)).trans (hA j s m hs hg)
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ‖orderFactor j.val‖ * ‖d‖ * (m ^ (N + 2) * b j y) :=
        mul_le_mul_of_nonneg_left hu' (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖orderFactor j.val‖ * (‖d‖ * m ^ (N + 2)) * b j y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (hb j y)
  rw [K.order_band_off hd ε hs l y hg,norm_zero]
  exact hn y

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
