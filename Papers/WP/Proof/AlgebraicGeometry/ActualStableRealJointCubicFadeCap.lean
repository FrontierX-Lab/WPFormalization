import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCapRing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleLayerLocal

/-! Extract the smooth angular correction in the cap square on a radial ring. -/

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
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Weak.Annuli

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


def fadeCapAt (ε : ℝ) (l : b₀) (y : V) (ξ : V →L[ℝ] ℝ) : ℝ :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    bendLinear (K.N.metrics.curvature 0 i y) (a⁻¹ • K.chartCorrection ε i y)
      ξ (-(localized hr t ε).curvature.val i y)

def fadeCap (ε δ : ℝ) (l : b₀) (y : V) : ℝ :=
  K.fadeCapAt ε l y (fderiv ℝ (K.radialCut δ (i₀ l)) y)

theorem fade_cap_sum (ε : ℝ) (l : b₀) (y : V) (ξ : V →L[ℝ] ℝ) :
    K.fadeCapAt ε l y ξ = ((V₀).normalized S₀ l).realWeight y *
      ∑ j : Fin d₀, probeWeight a 1 j * flux (K.N.metrics.curvature 0 (i₀ l) y)
        ((positiveNode a j / a) • K.capCurv ε (i₀ l) y)
        ((positiveNode a j / a) • K.chartCorrection ε (i₀ l) y) ξ := by
  have hd : 1 < d₀ := by
    have hs := K.stable
    unfold WP.dimension
    omega
  rw [fadeCapAt, ← bendCoeff_one, ← probe_flux K.positive _ _ _ _ hd]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [capCurv, smul_neg, smul_neg, smul_smul, smul_smul, div_mul_cancel₀ _ K.positive.ne',
    div_eq_mul_inv]

theorem fade_cap_smul (ε : ℝ) (l : b₀) (y : V) (r : ℝ) (ξ : V →L[ℝ] ℝ) :
    K.fadeCapAt ε l y (r • ξ) = r * K.fadeCapAt ε l y ξ := by
  rw [K.fade_cap_sum, K.fade_cap_sum, mul_left_comm r]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [flux_smul, mul_left_comm]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
