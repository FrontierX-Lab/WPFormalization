import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapMajorant

/-! The logarithmic step converts the radial derivative to the normal on each layer. -/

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


theorem fade_cap_layer (ε : ℝ) (m : ℕ) (l : b₀) {f : V → ℝ}
    (hf : K.coversLayers l (K.fadeCapNormal ε l) f)
    {B : ℝ} (hp : 0 ≤ B) (hB : ∀ x, ‖fderiv ℝ Real.smoothTransition x‖ ≤ B) :
    ∀ᵐ y, Annuli.step m * ‖K.fadeCap ε (radius m) l y‖ ≤
      2 * B * (layer (K.coreRadius (i₀ l)) m).indicator (fun z => ‖f z‖) y := by
  filter_upwards [small_full hr l] with y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · have hv : 0 ≤ (layer (K.coreRadius (i₀ l)) m).indicator (fun z => ‖f z‖) y :=
      Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    simp only [fadeCap, fadeCapAt, hw, zero_mul, norm_zero, mul_zero]
    positivity
  have hi := hy hw
  rw [fadeCap, (K.scaled_cut (radius m) hi.1).fderiv_eq]
  refine (scaled_estimate hB (K.core_diff hi.1) (K.fadeCapAt ε l y)
    (K.fade_cap_smul ε l y) m).trans ?_
  by_cases hm : y ∈ layer (K.coreRadius (i₀ l)) m
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    exact mul_le_mul_of_nonneg_left
      ((hf y ⟨K.in_core hw hm,hi.2⟩).trans (le_abs_self _)) (by positivity)
  rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
