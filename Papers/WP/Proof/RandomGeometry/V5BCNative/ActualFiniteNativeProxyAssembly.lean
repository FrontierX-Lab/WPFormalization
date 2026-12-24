import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteNativeLeafAssembly
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteGridProxySource

/-! Assemble the original finite Brownian comparison from the published
joint source at the actual finite leaf grid. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.MeasuredGeometry WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding

/-- The original finite compact GHP and untrimmed GP laws use the
constructed physical area-time clock and the actual core net. The
remaining original comparison input is the published finite leaf-grid
coupling, on one probability space with the same strict trees and codes. -/
theorem actual_finite_marked_Y13_of_coupled_leaf_grid
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n > 0, Q.map (tree n) = strictFiniteBCTreeLaw n)
    (code : ℕ → Ω → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hCodeLaw : ∀ n, Q.map (code n) = S.toMeasure)
    (heightLimit : Ω → C(I,ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val)
      atTop (𝓝 (heightLimit w)))
    (hProxy : ∀ᵐ w ∂Q,
      Tendsto (fun n => actualFiniteLeafPairProxyError F n (tree n w) (code n w)) atTop (𝓝 0)) :
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
    let ν := V.map (fun w => toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2))
    StrictFiniteBCContourLeafInputs F S (fun _ => Ω) (fun _ => Q) tree hTree ∧
      Tendsto (fun k : ℕ => finiteMarkedPaperCompactLaw F (k+2) (by omega)) atTop (𝓝 ν) ∧
      Tendsto (fun k : ℕ => finiteMarkedPaperFullGPLaw F (k+2) (by omega))
        atTop (𝓝 (ν.map compactToCompleteFiniteGP)) := by
  have hSize : ∀ᵐ w ∂Q, ∀ n : ℕ, 0 < n → (tree n w).val.1.numLeaves = n := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 0 < n
    · have hOnLaw : ∀ᵐ t ∂Q.map (tree n), t.val.1.numLeaves = n := by
        rw [hTreeLaw n hn]
        exact strict_bc_tree_ae_actual_size n hn
      exact (ae_of_ae_map (hTree n).aemeasurable hOnLaw).mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ hp => (hn hp).elim
  have hSizeEventual : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, (tree n w).val.1.numLeaves = n :=
    hSize.mono fun _ hw => (eventually_gt_atTop (0:ℕ)).mono fun n hn => hw n hn
  obtain ⟨δ,hδ,hDist,hDelta⟩ := actualFiniteContourLeaf_distortion_of_coupled_proxy_limit
    Q F S id tendsto_id tree code hCode hCodeLaw hTree hSizeEventual heightLimit hHeight hProxy
  exact actual_finite_marked_Y13_of_native_leaf_comparison (fun _ => Q) F S tree hTree hTreeLaw
    code hCode hCodeLaw Q tree hTree hTreeLaw heightLimit hHeight δ hδ hDelta hDist

end WP.V5.Brownian.BC.WPQStarClassCoupling
