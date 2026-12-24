import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCap

/-! Integrate smooth angular perturbations against the given scalar curvature. -/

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


theorem smooth_flux_integrable (l : b₀) {A : V → Alt d₀ 2} {η : V → Alt d₀ 1}
    {ξ : V → V →L[ℝ] ℝ} (hA : ContinuousOn A ((V₀).piece l).realSupport)
    (hη : ContinuousOn η ((V₀).piece l).realSupport)
    (hξ : ContinuousOn ξ ((V₀).piece l).realSupport) :
    Integrable fun y => ((V₀).normalized S₀ l).realWeight y *
      flux (K.N.metrics.curvature 0 (i₀ l) y) (A y) (η y) (ξ y) := by
  have hW : ContinuousOn (fun y => realModelOneWedge (ξ y) (η y)) ((V₀).piece l).realSupport := by
    let R := ContinuousLinearMap.smulRightL ℝ V (Alt d₀ 1)
    let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ V ℝ
    exact L.continuous.comp_continuousOn
      ((R.continuous.comp_continuousOn hξ).clm_apply hη)
  simp only [← localized_flux, localizedMass, Finset.mul_sum]
  refine integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => ?_
  have h := (mixed_limit K.N K.height _ (K.bound l) _
    ((hA.const_smul (node u)).add (hW.const_smul (node v)))).1
  simp_rw [full_weight] at h
  simp_rw [mul_left_comm _ (radialWeight u v), add_assoc (K.N.metrics.curvature 0 _ _)]
  exact h.const_mul _

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
