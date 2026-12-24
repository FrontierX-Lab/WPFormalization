import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCap

/-! Control the smooth cap contribution by a single integrable function on all layers. -/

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


def fadeCapNormal (ε : ℝ) (l : b₀) (y : V) : ℝ :=
  K.fadeCapAt ε l y (Annuli.normal (K.coreRadius (i₀ l)) y)

theorem fade_cap_majorant (hN : GoodPotential (stable_succ hr) K.N) (ε : ℝ) (l : b₀) :
    ∃ f, Integrable f ∧ K.coversLayers l (K.fadeCapNormal ε l) f := by
  obtain ⟨R,hR,hu⟩ := K.chart_bounds ε l
  obtain ⟨b,hi,_,hh⟩ := K.regular_majorant hN l hR
  obtain ⟨C,hC⟩ := ((V₀).piece l).compactReal.exists_bound_of_continuousOn
    ((V₀).normalized S₀ l).smoothReal.continuous.continuousOn
  let W := ∑ j : Fin d₀, ‖probeWeight a 1 j‖
  refine ⟨_,(hi.const_mul W).const_mul C,fun y hy => ?_⟩
  rw [fadeCapNormal, K.fade_cap_sum, norm_mul]
  have hw := hC y hy.1.1
  refine mul_le_mul hw ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    ((norm_nonneg _).trans hw)
  unfold W
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  obtain ⟨h₁,h₂⟩ := hu y hy.1.1
  obtain ⟨hp,_,hl⟩ := positiveNode_bounds K.positive j
  have hc : ‖positiveNode a j / a‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hp K.positive)]
    exact (div_le_one K.positive).mpr hl
  have h (k : ℕ) (T : Alt d₀ k) (ht : ‖T‖ ≤ R) :
      ‖(positiveNode a j / a) • T‖ ≤ R := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans ht
  simpa only [add_zero] using hh y hy 0 _ _ (by simpa using hR) (h _ _ h₁) (h _ _ h₂)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
