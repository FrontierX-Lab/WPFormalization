import Papers.WP.Proof.Spectral.V5LowEnergyCarrier
import Papers.WP.Proof.Probability.PoissonIntegralBound

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.ActualCompactMean
open Set MeasureTheory WP.Probability
open WP.V5.Task2.CriticalMoving
open scoped _root_.Topology CompactlySupported

/-- Every genuine compact test on [0,quarter) is supported below one strictly
positive subquarter endpoint. This retains the zero endpoint exactly. -/
lemma compact_test_positive_prefix (f:C_c(ActualOperator.LowEnergy,ℝ)) :
    ∃t:ℝ,t∈Ioo (0:ℝ) (1/4) ∧
      Function.support (f:ActualOperator.LowEnergy→ℝ)⊆{e|e.val≤t}:=by
  classical
  have hK:IsCompact (tsupport f):=f.hasCompactSupport
  by_cases hne:(tsupport f).Nonempty
  · obtain ⟨e,he,hmax⟩:=hK.exists_isMaxOn hne
      (continuous_subtype_val:Continuous (fun e:ActualOperator.LowEnergy=>e.val)).continuousOn
    refine ⟨(e.val+1/4)/2,⟨?_,?_⟩,?_⟩
    · have h0:=e.property.1
      linarith
    · have h4:=e.property.2
      linarith
    · intro x hx
      change x.val≤(e.val+1/4)/2
      have hle:=hmax (subset_tsupport f hx)
      change x.val≤e.val at hle
      have h4:=e.property.2
      linarith
  · exact ⟨1/8,by norm_num,fun e he=>False.elim (hne ⟨e,subset_tsupport f he⟩)⟩

end WP.V5.Stage1.ActualCompactMean
