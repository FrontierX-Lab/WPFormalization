import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFixedWeightBalance

/-! Extract the coefficient in the fixed curvature while retaining the differential of G. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (E : FixedClosed hr) (G : CrossWeight hr)
  (H : Height (stable_succ hr))

local notation "W₂" => heightWeight (hr := hr)

def fixedWeightPowerTerm (p k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  G.value i y * K.fixedPowerTerm E p k ε u l y +
    u (K.moment i y) * (((V₀).normalized S₀ l).realWeight y *
      fixedBend (K.N.metrics.curvature 0 i y) (E.form i y)
        (-(localized hr t ε).curvature.val i y)
        (collisionAngular hr t ε i y) (fderiv ℝ (G.value i) y) p k)

def fixedWeightPowerBalance (R : ℝ) (p k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  (W₂) H R (i₀ l) y * K.fixedWeightPowerTerm E G p k ε u l y +
    G.value (i₀ l) y * K.fixedPowerEdge E H R p k ε u l y

theorem fixed_weight_power_projection (R : ℝ) (p : ℕ) {k : ℕ} (hk : k < d₀)
    (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :
    K.fixedWeightPowerBalance E G H R p k ε u l y =
      ∑ j : Fin (d₀ + 1), fixedWeight p j * K.fixedWeightBalance E G H R (node j) k ε u l y := by
  let i := i₀ l
  have he : K.fixedWeightPowerBalance E G H R p k ε u l y =
      G.value i y * K.fixedPowerBalance E H R p k ε u l y +
      (W₂) H R i y * (u (K.moment i y) * (((V₀).normalized S₀ l).realWeight y *
        fixedBend (K.N.metrics.curvature 0 i y) (E.form i y)
          (-(localized hr t ε).curvature.val i y)
          (collisionAngular hr t ε i y) (fderiv ℝ (G.value i) y) p k)) := by
    dsimp only [fixedWeightPowerBalance, fixedWeightPowerTerm, fixedPowerTerm, fixedPowerBalance, i]
    ring
  rw [he, K.fixed_power_projection E H R p hk]
  simp only [fixedBend, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [i, fixedWeightBalance, fixedBackground, Pi.add_apply, Pi.smul_apply]
  ring

theorem fixed_weight_power_balance {R : ℝ} (hR : 0 < R) (p : ℕ) {k : ℕ} (hk : k < d₀)
    (ε : ℝ) {u : ℝ → ℝ} {c : ℝ} (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, a / 4 ≤ z → u z = c) :
    (∀ l, Integrable (K.fixedWeightPowerBalance E G H R p k ε u l)) ∧
      (∑ l, ∫ y, K.fixedWeightPowerBalance E G H R p k ε u l y) = 0 := by
  have h (i : Fin (d₀ + 1)) := K.fixed_weight_balance E G H hR (node i) hk ε hu hc
  obtain ⟨hi,he⟩ := finite_average (fixedWeight p)
    (fun i => K.fixedWeightBalance E G H R (node i) k ε u) (fun i => (h i).1)
  have hg (l : b₀) := funext (K.fixed_weight_power_projection E G H R p hk ε u l)
  simp_rw [hg]
  refine ⟨hi,he.trans ?_⟩
  exact Finset.sum_eq_zero fun i _ => by rw [(h i).2,mul_zero]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
