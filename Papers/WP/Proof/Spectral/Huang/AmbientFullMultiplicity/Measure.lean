import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Transport
import Papers.WP.Proof.Spectral.Huang.FullMultiplicity.PhysicalActual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.AmbientMultiplicity
open WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Spectral.FullMultiplicity
open WP.V5.Spectral.PhysicalEnergy
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Wrappers
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology CompactlySupported
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(S:SpectralGeometry H){g n:ℕ}
variable (A:AmbientRealization H) {hc:CompleteAmbient A}(RH:AmbientSpectralRealization A S)
  (B:SourceBundle A hc)(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)
include RH

/-- Exact equality with the actual closed-operator measure, including its
full multiplicities and the zero-weight convention at the ambient endpoint.
The proof groups every original RH index by physical energy and uses the
proved complex-linear eigenspace equivalence. -/
theorem actual_lowEnergyMeasure_eq_source (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0)) :
    ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)=
      sourceEnergyMeasure S X := by
  classical
  apply Measure.ext
  intro U hU
  rw [ActualOperator.lowEnergyMeasure,sourceEnergyMeasure,Measure.sum_apply _ hU,Measure.sum_apply _ hU]
  rw [←ENNReal.tsum_fiberwise (fun j:SubquarterIndex S X=>
    Measure.dirac (indexEnergy S X j) U) (indexEnergy S X)]
  apply tsum_congr
  intro e
  by_cases hp:0 < e.val
  · rw [ite_eq_left hp,actual_multiplicity_eq_exact_count A S RH B W hGraph g n hs X e.val hp e.property.2,
      Measure.smul_apply]
    let : Finite (ExactIndex S X e.val):=exactIndex_finite A S RH X e.val e.property.2
    let : Finite ((indexEnergy S X) ⁻¹' {e}):=Finite.of_equiv _ (indexFiberEquiv S X e).symm
    let : Fintype ((indexEnergy S X) ⁻¹' {e}):=Fintype.ofFinite _
    have hcard:Nat.card ((indexEnergy S X) ⁻¹' {e})=Nat.card (ExactIndex S X e.val):=
      Nat.card_congr (indexFiberEquiv S X e)
    have hv:∀j:((indexEnergy S X) ⁻¹' {e}),
        Measure.dirac (indexEnergy S X j.val) U=Measure.dirac e U:=by
      intro j
      rw [show indexEnergy S X j.val=e from j.property]
    simp_rw [hv]
    rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul]
    change (Nat.card (ExactIndex S X e.val):ENNReal)*Measure.dirac e U=
      (Fintype.card ((indexEnergy S X) ⁻¹' {e}):ENNReal)*Measure.dirac e U
    rw [←Nat.card_eq_fintype_card,hcard]
  · rw [ite_eq_right hp]
    change 0=_
    have hemp:IsEmpty ((indexEnergy S X) ⁻¹' {e}):=⟨by
      intro j
      apply hp
      have hj:indexEnergy S X j.val=e:=j.property
      simpa only [←hj] using indexEnergy_positive S X j.val⟩
    let : IsEmpty ((indexEnergy S X) ⁻¹' {e}):=hemp
    simp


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



/-- Literal actual full-multiplicity Cc integral, with no arbitrary spectral
measure or matching premise. -/
theorem actual_integral_eq_source_modes (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(F:C_c(ActualOperator.LowEnergy,ℝ)) :
    (∫e,F e ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X))=
      ∑'j:SubquarterIndex S X,F (indexEnergy S X j) := by
  rw [actual_lowEnergyMeasure_eq_source S A RH B W hGraph g n hs X]
  exact source_measure_integral S A RH X F


/-- Original S/RH physical statistic equals the integral against the SAME
actual closed-operator full-multiplicity measure. No zero eigenvalue is
inserted; tests themselves may have nonzero value at zero. -/
theorem actual_integral_eq_original_energy_statistic (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(F:C_c(ActualOperator.LowEnergy,ℝ)) :
    (∫e,F e ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X))=
      sourceEnergyStatistic S X F := by
  rw [actual_integral_eq_source_modes S A RH B W hGraph g n hs X F]
  calc
    _ = ∑'j:SubquarterIndex S X,sourceEnergyTerm S X F j.val :=
      tsum_congr (fun j=>(sourceEnergyTerm_on_index S X F j).symm)
    _ = sourceEnergyStatistic S X F :=
      tsum_subtype_eq_of_support_subset (sourceEnergyTerm_support_subquarter S X F)


end WP.V5.AmbientMultiplicity
