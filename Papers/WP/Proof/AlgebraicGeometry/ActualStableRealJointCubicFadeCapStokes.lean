import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapParts

/-! A signed identity for the regularized cap correction at every cutoff scale. -/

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

open Physical OpenSmoothChartArrows WP.External Weak Weak.Annuli Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


theorem fade_weight_test (l : b₀) :
    Test ((V₀).normalized S₀ l).realWeight ((Y₀).chart (i₀ l)) := by
  let w := (V₀).normalized S₀ l
  have hs : tsupport w.realWeight ⊆ w.realSupport :=
    closure_minimal w.supportReal w.compactReal.isClosed
  exact ⟨w.smoothReal, w.compactReal.of_isClosed_subset (isClosed_tsupport _) hs,
    fun _ hy => w.inside (hs hy)⟩

theorem fade_cap_stokes (ε δ : ℝ) (j : ℕ) (l : b₀) :
    (∫ y, ((V₀).normalized S₀ l).realWeight y *
      bendLinear (K.fadeRegular j l y) (a⁻¹ • K.chartCorrection ε (i₀ l) y)
        (fderiv ℝ (K.radialCut δ (i₀ l)) y) (-(localized hr t ε).curvature.val (i₀ l) y)) =
    ∫ y, K.radialTail δ (i₀ l) y *
      (bendLinear (K.fadeRegular j l y) (a⁻¹ • K.chartCorrection ε (i₀ l) y)
        (fderiv ℝ ((V₀).normalized S₀ l).realWeight y)
        (-(localized hr t ε).curvature.val (i₀ l) y) +
       ((V₀).normalized S₀ l).realWeight y *
        capSquare (K.fadeRegular j l y) ((localized hr t ε).curvature.val (i₀ l) y)) := by
  have hd : 1 < d₀ := by
    have hs := K.stable
    unfold WP.dimension
    omega
  refine chart_bend_parts K.positive hd ((Y₀).chartOpen _) (fade_weight_test (hr := hr) l)
    (fun _ hy => K.fade_regular_closed j l hy)
    (fun _ hy => K.fade_angle_derivative ε l hy)
    (fun _ hy => K.radial_smooth δ hy) ?_
  intro y hy
  filter_upwards [((Y₀).chartOpen _).eventually_mem hy] with z hz
  exact Set.indicator_of_mem hz _

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
