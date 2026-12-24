import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeSideLimit

/-! The moment pairing converges to the compact coefficient as the height is exhausted. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


local notation "W₂" => heightWeight (hr := hr)

theorem height_cap_limit (H : Height hr₁) (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    {k : ℕ} (hk : k < d₀) (ε : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {s C c : ℝ} (hs : 0 < s) (hz : ∀ z, z ≤ s → u z = 0) (hm : ∀ z, ‖u z‖ ≤ C)
    (hc : ∀ z, a / 4 ≤ z → u z = c) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.heightCapFlux k ε u l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.heightCapFlux k ε u l y)
      atTop (𝓝 (∑ l, ∫ y, u (K.moment (i₀ l) y) * K.heightCapCoeff k ε l y)) := by
  have hv := K.height_cap_volume_limit H k ε hu.continuous hm
  obtain ⟨he,ht⟩ := K.height_cap_edge_limit H hN hb ε hu.continuous hs hz hm hk
  have ht' := (tendsto_finsetSum Finset.univ fun l _ => (hv l).2.2).sub ht
  rw [sub_zero] at ht'
  have heq (R : ℝ) (l : b₀) (y : V) :
      (W₂) H R (i₀ l) y * K.heightCapFlux k ε u l y =
        K.heightCapBalance H R k ε u l y +
          (W₂) H R (i₀ l) y * (u (K.moment (i₀ l) y) * K.heightCapCoeff k ε l y) -
          K.heightCapEdge H R k ε u l y := by
    rw [heightCapBalance, sub_add_cancel, add_sub_cancel_right]
  simp_rw [heq]
  constructor
  · filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with R hi hR l
    have h := (K.height_cap_balance H hR hk ε hu hc).1 l
    exact (h.add ((hv l).2.1 R)).sub (hi l)
  apply ht'.congr'
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with R hi hR
  obtain ⟨h,hz'⟩ := K.height_cap_balance H hR hk ε hu hc
  let v := fun l y => (W₂) H R (i₀ l) y *
    (u (K.moment (i₀ l) y) * K.heightCapCoeff k ε l y)
  trans ∑ l, ((∫ y, K.heightCapBalance H R k ε u l y) + (∫ y, v l y) -
    (∫ y, K.heightCapEdge H R k ε u l y))
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hz', zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (congrArg (· - ∫ y, K.heightCapEdge H R k ε u l y)
    (integral_add (h l) ((hv l).2.1 R)).symm).trans
    (integral_sub ((h l).add ((hv l).2.1 R)) (hi l)).symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
