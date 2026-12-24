import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstRise

/-! The first two active orders, with the square of the other curvature held fixed. -/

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


variable (E : FixedClosed hr) (H : Height (stable_succ hr))

def fixedFirstBalance (R ε s : ℝ) (l : b₀) (y : V) :=
  K.fixedPowerBalance E H R 2 0 ε (deriv (rise s)) l y -
    2 * K.fixedPowerBalance E H R 2 1 ε (rise s) l y

theorem fixed_first_balance {R : ℝ} (hR : 0 < R) (hd : 1 < d₀) (ε : ℝ) {s : ℝ}
    (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    (∀ l, Integrable (K.fixedFirstBalance E H R ε s l)) ∧
      (∑ l, ∫ y, K.fixedFirstBalance E H R ε s l y) = 0 := by
  have h : ContDiff ℝ 1 (rise s) := by simpa using order_rise_smooth s 0
  have h' : ContDiff ℝ 1 (deriv (rise s)) := by simpa using order_rise_smooth s 1
  have hc : ∀ z, a / 4 ≤ z → rise s z = 1 :=
    fun _ hz => rise_right hs (by linarith)
  have hc' : ∀ z, a / 4 ≤ z → deriv (rise s) z = 0 := by
    intro z hz
    simpa using order_rise_off hs (x := z) (fun h => (hu.trans hz).not_gt h.2) 0
  obtain ⟨hi₀,h₀⟩ := K.fixed_square_balance E H hR (zero_lt_one.trans hd) ε h' hc'
  obtain ⟨hi₁,h₁⟩ := K.fixed_square_balance E H hR hd ε h hc
  refine ⟨fun l => (hi₀ l).sub ((hi₁ l).const_mul 2),?_⟩
  unfold fixedFirstBalance
  simp_rw [fun l => integral_sub (hi₀ l) ((hi₁ l).const_mul 2),integral_const_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,h₀,h₁,mul_zero,sub_zero]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
