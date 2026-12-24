import Papers.WP.Proof.Spectral.Huang.FullMultiplicity.Measure
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.ContinuousMap.CompactlySupported

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.FullMultiplicity
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Wrappers
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology CompactlySupported
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(S:SpectralGeometry H)
  (A:HuangCarrierGeometry G H)(RH:HuangSpectralRealization G H A S){g n:ℕ}

/-- Every compact physical energy support is separated from the quarter
endpoint. Zero is allowed in the support. -/
lemma compact_energy_upper_bound (K:Set ActualOperator.LowEnergy)(hK:IsCompact K) :
    ∃t:ℝ,t < 1/4 ∧ ∀e∈K,e.val ≤ t := by
  rcases K.eq_empty_or_nonempty with h|h
  · subst K
    exact ⟨0,by norm_num,by simp⟩
  · obtain ⟨e,he,hm⟩:=hK.exists_isGreatest h
    exact ⟨e.val,e.property.2,fun f hf=>hm hf⟩

include RH
lemma compact_source_indices_finite (X:G.Moduli g n (fun _=>0))
    (K:Set ActualOperator.LowEnergy)(hK:IsCompact K) :
    {j:SubquarterIndex S X | indexEnergy S X j∈K}.Finite := by
  obtain ⟨t,ht,hKbound⟩:=compact_energy_upper_bound K hK
  have hf:=RH.finite_below g n X t ht
  have hi: Set.InjOn (Subtype.val:SubquarterIndex S X→ℕ)
      ((Subtype.val:SubquarterIndex S X→ℕ) ⁻¹'
        {j:ℕ | ∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ ell ≤ t}):=
    Subtype.val_injective.injOn
  exact (hf.preimage hi).subset (fun j hj=>
    ⟨(indexEnergy S X j).val,indexEnergy_spec S X j,hKbound _ hj⟩)

lemma compact_source_test_summable (X:G.Moduli g n (fun _=>0))
    (F:C_c(ActualOperator.LowEnergy,ℝ)) :
    Summable (fun j:SubquarterIndex S X=>F (indexEnergy S X j)) := by
  apply summable_of_hasFiniteSupport
  exact (compact_source_indices_finite S A RH X (tsupport F) F.hasCompactSupport).subset
    (fun j hj=>subset_tsupport _ hj)

/-- True integral over the original sum of Dirac modes; compact support and
RH's actual finite catalogue prove absolute convergence and integrability. -/
lemma source_measure_integrable (X:G.Moduli g n (fun _=>0))
    (F:C_c(ActualOperator.LowEnergy,ℝ)) : Integrable F (sourceEnergyMeasure S X) := by
  apply integrable_sum_measure
  · intro j
    exact integrable_dirac (by simp)
  · simpa only [integral_dirac] using (compact_source_test_summable S A RH X F).norm

lemma source_measure_integral (X:G.Moduli g n (fun _=>0))
    (F:C_c(ActualOperator.LowEnergy,ℝ)) :
    (∫e,F e ∂sourceEnergyMeasure S X)=∑'j:SubquarterIndex S X,F (indexEnergy S X j) := by
  rw [sourceEnergyMeasure,integral_sum_measure (source_measure_integrable S A RH X F)]
  simp only [integral_dirac]

variable (B:SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)

/-- Literal actual full-multiplicity Cc integral, with no arbitrary spectral
measure or matching premise. -/
theorem actual_integral_eq_source_modes (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(F:C_c(ActualOperator.LowEnergy,ℝ)) :
    (∫e,F e ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X))=
      ∑'j:SubquarterIndex S X,F (indexEnergy S X j) := by
  rw [actual_lowEnergyMeasure_eq_source S A RH B W hGraph g n hs X]
  exact source_measure_integral S A RH X F

end WP.V5.Spectral.FullMultiplicity
