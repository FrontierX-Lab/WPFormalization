import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraLipschitz
import Mathlib.Topology.MetricSpace.Contracting

/-! A genuine Banach fixed point of the literal analytic-pair operator. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric

variable {ρ : ℝ}

/-- The affine pair operator acts on the complete actual disk algebra. -/
def pairVolterraMap (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (k F : ℂ → ℂ)
    (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hFc : ContinuousOn F (closedBall (0 : ℂ) ρ))
    (hFa : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ)) (qρ : ℂ)
    (u : DiskAlgebra ρ × DiskAlgebra ρ) : DiskAlgebra ρ × DiskAlgebra ρ :=
  (diskAlgebraOfFunction (pairNextA ρ k F (extendValue u.1.val) (extendValue u.2.val) qρ)
    (pairNextA_continuousOn hρ.le hρ1 hk.continuousOn u.1.continuousOn_extendValue qρ)
    (pairNextA_analyticOnNhd hρ hρ1 hk u.1.analyticOnNhd_extendValue qρ),
   diskAlgebraOfFunction (pairNextB ρ k F (extendValue u.1.val) (extendValue u.2.val))
    (pairNextB_continuousOn hρ hρ1 hk hFc hFa u.1.continuousOn_extendValue
      u.2.continuousOn_extendValue u.2.analyticOnNhd_extendValue)
    (pairNextB_analyticOnNhd hρ hρ1 hk hFa u.1.continuousOn_extendValue
      u.2.continuousOn_extendValue u.2.analyticOnNhd_extendValue))

lemma pairVolterraMap_dist_le {C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC : 1 ≤ C)
    (k F : ℂ → ℂ) (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hFc : ContinuousOn F (closedBall (0 : ℂ) ρ))
    (hFa : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C) (qρ : ℂ)
    (u v : DiskAlgebra ρ × DiskAlgebra ρ) :
    dist (pairVolterraMap hρ hρ1 k F hk hFc hFa qρ u)
      (pairVolterraMap hρ hρ1 k F hk hFc hFa qρ v) ≤ 28 * ρ * C * dist u v := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hA (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ρ) :
      ‖extendValue u.1.val z - extendValue v.1.val z‖ ≤ dist u v := by
    rw [extendValue_coe u.1.val ⟨z, hz⟩, extendValue_coe v.1.val ⟨z, hz⟩, ← dist_eq_norm]
    exact (DiskAlgebra.dist_eval_le u.1 v.1 ⟨z, hz⟩).trans (le_max_left _ _)
  have hB (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ρ) :
      ‖extendValue u.2.val z - extendValue v.2.val z‖ ≤ dist u v := by
    rw [extendValue_coe u.2.val ⟨z, hz⟩, extendValue_coe v.2.val ⟨z, hz⟩, ← dist_eq_norm]
    exact (DiskAlgebra.dist_eval_le u.2 v.2 ⟨z, hz⟩).trans (le_max_right _ _)
  rw [Prod.dist_eq]
  apply max_le
  · rw [DiskAlgebra.dist_eq]
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro z
    rw [dist_eq_norm]
    change ‖pairNextA ρ k F (extendValue u.1.val) (extendValue u.2.val) qρ z -
      pairNextA ρ k F (extendValue v.1.val) (extendValue v.2.val) qρ z‖ ≤ _
    have h := pairNextA_sub_norm_le hρ hρ1 hC0 (dist_nonneg : 0 ≤ dist u v) hk hFc hFa
      u.1.continuousOn_extendValue u.2.continuousOn_extendValue
      v.1.continuousOn_extendValue v.2.continuousOn_extendValue
      u.2.analyticOnNhd_extendValue v.2.analyticOnNhd_extendValue hb hA hB qρ z.property
    have hcoeff : 6 * (3 * C + 1) + 2 * (C + 1) ≤ 28 * C := by linarith
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hρ.le) (dist_nonneg : 0 ≤ dist u v)
    nlinarith
  · rw [DiskAlgebra.dist_eq]
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro z
    rw [dist_eq_norm]
    change ‖pairNextB ρ k F (extendValue u.1.val) (extendValue u.2.val) z -
      pairNextB ρ k F (extendValue v.1.val) (extendValue v.2.val) z‖ ≤ _
    have h := pairNextB_sub_norm_le hρ hρ1 hC0 (dist_nonneg : 0 ≤ dist u v) hk hFc hFa
      u.1.continuousOn_extendValue u.2.continuousOn_extendValue
      v.1.continuousOn_extendValue v.2.continuousOn_extendValue
      u.2.analyticOnNhd_extendValue v.2.analyticOnNhd_extendValue hb hA hB z.property
    have hcoeff : 6 * (3 * C + 1) ≤ 28 * C := by linarith
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hρ.le) (dist_nonneg : 0 ≤ dist u v)
    nlinarith

lemma pairVolterraMap_contracting {C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hC : 1 ≤ C) (hsmall : 56 * ρ * C ≤ 1)
    (k F : ℂ → ℂ) (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hFc : ContinuousOn F (closedBall (0 : ℂ) ρ))
    (hFa : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C) (qρ : ℂ) :
    ContractingWith (1 / 2) (pairVolterraMap hρ hρ1 k F hk hFc hFa qρ) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  have h := pairVolterraMap_dist_le hρ hρ1 hC k F hk hFc hFa hb qρ u v
  have hc : 28 * ρ * C ≤ (1 / 2 : ℝ) := by linarith
  have hm := mul_le_mul_of_nonneg_right hc (dist_nonneg : 0 ≤ dist u v)
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at *
  exact h.trans hm

/-- This is an actual existence theorem, rather than a fixed-point assumption. -/
theorem exists_pairVolterra_fixedPoint {C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hC : 1 ≤ C) (hsmall : 56 * ρ * C ≤ 1)
    (k F : ℂ → ℂ) (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hFc : ContinuousOn F (closedBall (0 : ℂ) ρ))
    (hFa : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C) (qρ : ℂ) :
    ∃ u : DiskAlgebra ρ × DiskAlgebra ρ,
      pairVolterraMap hρ hρ1 k F hk hFc hFa qρ u = u := by
  have hc := pairVolterraMap_contracting hρ hρ1 hC hsmall k F hk hFc hFa hb qρ
  exact ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt⟩

end WP.Analysis.PainleveBorel
