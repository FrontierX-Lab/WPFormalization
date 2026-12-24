import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedBalance
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedPolynomial

/-! The scalar moment test paired with a prescribed power of the fixed closed form. -/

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


variable (E : FixedClosed hr)

def fixedPowerFlux (p k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y * (deriv u (K.moment i y) *
    fixedBend (K.N.metrics.curvature 0 i y) (E.form i y)
      (-(localized hr t ε).curvature.val i y)
      (collisionAngular hr t ε i y) (fderiv ℝ (K.moment i) y) p k)

def fixedPowerEdge (H : Height hr₁) (R : ℝ) (p k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y * (u (K.moment i y) *
    fixedBend (K.N.metrics.curvature 0 i y) (E.form i y)
      (-(localized hr t ε).curvature.val i y)
      (collisionAngular hr t ε i y) (fderiv ℝ ((W₂) H R i) y) p k)

def fixedPowerCoeff (p k : ℕ) (ε : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    -fixedVolume (K.N.metrics.curvature 0 i y) (E.form i y)
      (-(localized hr t ε).curvature.val i y) p (k + 1)

variable (H : Height (stable_succ hr))

def fixedPowerBalance (R : ℝ) (p k : ℕ) (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :=
  (W₂) H R (i₀ l) y * K.fixedPowerFlux E p k ε u l y +
    K.fixedPowerEdge E H R p k ε u l y -
    (W₂) H R (i₀ l) y * (u (K.moment (i₀ l) y) * K.fixedPowerCoeff E p k ε l y)

theorem fixed_power_projection (R : ℝ) (p : ℕ) {k : ℕ} (hk : k < d₀)
    (ε : ℝ) (u : ℝ → ℝ) (l : b₀) (y : V) :
    K.fixedPowerBalance E H R p k ε u l y =
      ∑ j : Fin (d₀ + 1), fixedWeight p j * K.fixedBalance E H R (node j) k ε u l y := by
  simp only [fixedPowerBalance,fixedPowerFlux,fixedPowerEdge,fixedPowerCoeff,fixedVolume,
    fixedBend,fixedBalance,fixedFlux,fixedEdge,K.fixed_coeff_order E _ hk,
    fixedBackground,Pi.add_apply,Pi.smul_apply,mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem fixed_power_balance {R : ℝ} (hR : 0 < R) (p : ℕ) {k : ℕ} (hk : k < d₀)
    (ε : ℝ) {u : ℝ → ℝ} {c : ℝ} (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, a / 4 ≤ z → u z = c) :
    (∀ l, Integrable (K.fixedPowerBalance E H R p k ε u l)) ∧
      (∑ l, ∫ y, K.fixedPowerBalance E H R p k ε u l y) = 0 := by
  have h (i : Fin (d₀ + 1)) := K.fixed_flux_balance E H hR hk ε hu hc (node i)
  obtain ⟨hi,he⟩ := finite_average (fixedWeight p)
    (fun i => K.fixedBalance E H R (node i) k ε u) (fun i => (h i).1)
  have hg (l : b₀) := funext (K.fixed_power_projection E H R p hk ε u l)
  simp_rw [hg]
  refine ⟨hi,he.trans ?_⟩
  exact Finset.sum_eq_zero fun i _ => by rw [(h i).2,mul_zero]

theorem fixed_square_balance {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : k < d₀)
    (ε : ℝ) {u : ℝ → ℝ} {c : ℝ} (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, a / 4 ≤ z → u z = c) :
    (∀ l, Integrable (K.fixedPowerBalance E H R 2 k ε u l)) ∧
      (∑ l, ∫ y, K.fixedPowerBalance E H R 2 k ε u l y) = 0 :=
  K.fixed_power_balance E H hR 2 hk ε hu hc

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
