import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapIntegrable
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapLayer

/-! The absolute integrals of the smooth cap term are summable with logarithmic step. -/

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


theorem fade_cap_summable (hN : GoodPotential (stable_succ hr) K.N) (ε : ℝ) :
    (∀ m l, Integrable (K.fadeCap ε (radius m) l)) ∧
    Summable (fun m => Annuli.step m * ∑ l, ∫ y, ‖K.fadeCap ε (radius m) l y‖) := by
  refine ⟨fun m => K.fade_cap_integrable ε (radius m), ?_⟩
  choose f hf hu using K.fade_cap_majorant hN ε
  obtain ⟨B,hp,hB⟩ := Gauge.transition_bound
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (step_positive m).le
      (Finset.sum_nonneg fun l _ => integral_nonneg fun _ => norm_nonneg _))
    (fun m => ?_) (K.layerBound_summable B hf)
  unfold layerBound
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono_ae ((K.fade_cap_integrable ε (radius m) l).norm.const_mul _)
    (((hf l).norm.indicator (K.radius_meas (i₀ l) measurableSet_Ioo)).const_mul _)
    (K.fade_cap_layer ε m l (hu l) hp hB)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
