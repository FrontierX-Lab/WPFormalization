import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstRise
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderHeight

/-! Cancellation of a single angular flux against the matching compact coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology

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

local notation "W₂" => heightWeight (hr := hr)

private theorem rise_profile {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) (r : ℕ) :
    ∃ C c : ℝ, (∀ z, z ≤ s / 2 → iteratedDeriv r (rise s) z = 0) ∧
      (∀ z, ‖iteratedDeriv r (rise s) z‖ ≤ C) ∧
      ∀ z, a / 4 ≤ z → iteratedDeriv r (rise s) z = c := by
  cases r with
  | zero =>
    rw [iteratedDeriv_zero]
    refine ⟨1, 1, fun _ h => rise_left hs (h.trans (half_le_self hs.le)), ?_,
      fun _ h => rise_right hs (by linarith)⟩
    intro z
    rw [rise, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  | succ r =>
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := s / 2) (b := 3 * s)).exists_bound_of_continuousOn
      (order_rise_smooth s (r + 1)).continuous.continuousOn
    refine ⟨|C|, 0, fun _ h => order_rise_off hs (fun hz => h.not_gt hz.1) r, ?_,
      fun _ h => order_rise_off hs (fun hz => (hu.trans h).not_gt hz.2) r⟩
    intro z
    by_cases hz : z ∈ Set.Ioo (s / 2) (3 * s)
    · exact (hC z ⟨hz.1.le, hz.2.le⟩).trans (le_abs_self _)
    rw [order_rise_off hs hz r, norm_zero]
    exact abs_nonneg _

theorem single_flux_limit (H : Height (stable_succ hr))
    (hN : GoodPotential (stable_succ hr) K.N) (hb : K.HeightBound H)
    {j : ℕ} (hj : j < d₀) (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) (r : ℕ) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y => (W₂) H R (i₀ l) y *
      (K.heightCapFlux j ε (iteratedDeriv r (rise s)) l y -
        iteratedDeriv r (rise s) (K.moment (i₀ l) y) * K.heightCapCoeff j ε l y)) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y *
      (K.heightCapFlux j ε (iteratedDeriv r (rise s)) l y -
        iteratedDeriv r (rise s) (K.moment (i₀ l) y) * K.heightCapCoeff j ε l y))
      atTop (𝓝 0) := by
  obtain ⟨C,c,hz,hm,hc⟩ := rise_profile hs hu r
  let u := iteratedDeriv r (rise s)
  have h := order_rise_smooth s r
  obtain ⟨hi,ht⟩ := K.height_cap_edge_limit H hN hb ε h.continuous (half_pos hs) hz hm hj
  have he (R : ℝ) (l : b₀) (y : V) :
      (W₂) H R (i₀ l) y * (K.heightCapFlux j ε u l y -
        u (K.moment (i₀ l) y) * K.heightCapCoeff j ε l y) =
      K.heightCapBalance H R j ε u l y - K.heightCapEdge H R j ε u l y := by
    rw [heightCapBalance, mul_sub, sub_right_comm, add_sub_cancel_right]
  dsimp only [u] at he
  simp_rw [he]
  constructor
  · filter_upwards [hi, eventually_gt_atTop (0 : ℝ)] with R hR hp l
    exact ((K.height_cap_balance H hp hj ε h hc).1 l).sub (hR l)
  have ht' := ht.neg
  rw [neg_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [hi, eventually_gt_atTop (0 : ℝ)] with R hR hp
  obtain ⟨hb',hb₀⟩ := K.height_cap_balance H hp hj ε h hc
  simp_rw [fun l => integral_sub (hb' l) (hR l)]
  rw [Finset.sum_sub_distrib, hb₀, zero_sub]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
