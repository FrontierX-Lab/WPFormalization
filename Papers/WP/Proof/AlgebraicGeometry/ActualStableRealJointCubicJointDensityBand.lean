import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityBandMajorant
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointTransport

/-! A uniform linear bound for the weighted band term at the two physical scales. -/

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

theorem weighted_band_bound (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (H : Height hr₁) (hd : 1 < d₀) (ε : ℝ)
    (τ : Equiv.Perm (Fin (n + 1))) (u : Fin n) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ G : CrossWeight hr,
      (∀ i, G.value i = iteratedDeriv 2 (rise (s ^ 2)) ∘ K.otherMoment τ u i) →
      ∀ R, ‖K.weightedBandIntegral G H ε s R‖ ≤ s * C := by
  obtain ⟨A,hA,hg⟩ := second_scale_bound
  choose δ b hδ hi hp hbound using K.first_band_majorant hK hN ε hd
  refine ⟨A * ∑ l, ∫ y, b l y, ?_⟩
  have hδ' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ l, s < δ l :=
    eventually_all.mpr fun l => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hδ l))
  filter_upwards [self_mem_nhdsWithin,hδ'] with s hs hsδ G hG R
  change 0 < s at hs
  rw [weightedBandIntegral, ← mul_assoc, Finset.mul_sum]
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
  have he : ‖G.value (i₀ l) y‖ * s ^ 4 ≤ A := by
    rw [hG, Function.comp_apply]
    exact hg _ hs _
  calc
    _ ≤ ‖G.value (i₀ l) y‖ * (s ^ 5 * b l y) :=
      mul_le_mul_of_nonneg_left (hbound l y (hy hw) s hs (hsδ l)) (norm_nonneg _)
    _ = s * (‖G.value (i₀ l) y‖ * s ^ 4) * b l y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hs.le) hp'

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
