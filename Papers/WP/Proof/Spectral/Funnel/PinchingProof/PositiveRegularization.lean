import Papers.WP.Proof.Spectral.Funnel.PinchingProof.Continuation
import Papers.WP.Proof.External.Classical.SchulzeFunnel.FullSmall
import Papers.WP.Proof.Spectral.Funnel.SchulzeFactors.Factors

/-! OWN application/restriction of the three-phantom source theorem. The
old uninhabited hSch proposal is now DERIVED for this actual normal family,
not assumed or re-admitted. The beta polynomial is still not substituted here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.PinchingProof
open WP.V5.Spectral WP.V5.Task2.CriticalMoving.Next Set
open scoped NNReal

theorem actual_positive_full_small_regularization (F : SchulzeExact.NormalSourceFamily) :
    SchulzeProposal.ActualSmallSpectrumRegularizationProposal (SchulzeExact.positiveFamily F) := by
  intro Z hZ
  obtain ⟨Zbase, hbase, _hjoint⟩ := SchulzePrior.joint_normalized_continuity
  let Zall := spliceContinuation Z Zbase
  have hAll : SchulzeExact.ActualContinuation Zall := splice_actual_continuation Z Zbase hZ hbase
  obtain ⟨hfinite, R, hR, hbound⟩ := SchulzePrior.full_small_regularization F Zall hAll
  refine ⟨positive_small_finiteness F hfinite,
    (fun s z => R ⟨s.val, s.property.le⟩ z), ?_, ?_⟩
  · intro s
    refine ⟨(hR ⟨s.val, s.property.le⟩).1, ?_⟩
    intro z hz
    have hr := (hR ⟨s.val, s.property.le⟩).2 z hz
    refine ⟨hr.1, ?_⟩
    rw [SchulzeFactors.source_three_phantom_factor s.val s.property z]
    have he := hr.2
    change spliceContinuation Z Zbase ⟨s.val, s.property.le⟩ z = _ at he
    rw [splice_positive, SchulzeExact.positive_edge_eq, positive_spectral_polynomial] at he
    exact he
  · intro S hS K hK hsub
    obtain ⟨c, C, hc, hC, hb⟩ := hbound S hS K hK hsub
    refine ⟨c, C, hc, hC, ?_⟩
    intro s hs z hz
    exact hb ⟨s.val, s.property.le⟩ hs z hz

end WP.V5.Spectral.PinchingProof
