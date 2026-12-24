import Papers.WP.Proof.Spectral.Huang.PhysicalLimitFamily.Complete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.LowEnergyTailTransfer
open Set MeasureTheory Filter WP.External
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open FullMultiplicity PhysicalEnergy PhysicalFamily
open CriticalCountProof CriticalMeanProof
open scoped _root_.Topology CompactlySupported ENNReal
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}
  (S:SpectralGeometry H){g n:ℕ}

/-- A positive low prefix is the sum of ALL original repeated catalogue
indices. This pointwise identity has no source-continuity assumption. -/
lemma source_prefix_as_nat_tsum (X:G.Moduli g n (fun _=>0))(t:ℝ)(ht:t < 1/4) :
    sourceEnergyMeasure S X {e | e.val ≤ t}=
      ∑'j:ℕ,if (∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ ell ≤ t) then (1:ENNReal) else 0 := by
  classical
  let U:Set ActualOperator.LowEnergy:={e | e.val ≤ t}
  have hU:MeasurableSet U:=measurableSet_le measurable_subtype_coe measurable_const
  let f:ℕ→ENNReal:=fun j=>if (∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ ell ≤ t) then 1 else 0
  have hsub:Function.support f ⊆ {j:ℕ | ∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ ell < 1/4}:=by
    intro j hj
    by_cases hp:∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ ell ≤ t
    · obtain ⟨ell,he,hle⟩:=hp
      exact ⟨ell,he,hle.trans_lt ht⟩
    · exact (hj (by simp only [f,ite_eq_right hp])).elim
  rw [sourceEnergyMeasure,Measure.sum_apply _ hU]
  calc
    _ = ∑'j:SubquarterIndex S X,f j.val:=by
      apply tsum_congr
      intro j
      have hp:(∃ell:ℝ,S.positiveEigenvalue X j.val=some ell ∧ ell ≤ t) ↔
          (indexEnergy S X j).val ≤ t:=by
        constructor
        · rintro ⟨ell,he,hle⟩
          have heq:=Option.some.inj ((indexEnergy_spec S X j).symm.trans he)
          exact heq ▸ hle
        · intro hle
          exact ⟨_,indexEnergy_spec S X j,hle⟩
      rw [Measure.dirac_apply' _ hU]
      change (if (indexEnergy S X j).val ≤ t then (1:ENNReal) else 0)=f j.val
      simp only [f,hp]
    _ = _:=tsum_subtype_eq_of_support_subset hsub

lemma source_prefix_measurable (g n:ℕ)(t:ℝ)(ht:t < 1/4) :
    Measurable (fun X:G.Moduli g n (fun _=>0)=>sourceEnergyMeasure S X {e | e.val ≤ t}) := by
  have he:(fun X:G.Moduli g n (fun _=>0)=>sourceEnergyMeasure S X {e | e.val ≤ t})=
      (fun X=>∑'j:ℕ,if (∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ ell ≤ t) then (1:ENNReal) else 0):=
    funext (fun X=>source_prefix_as_nat_tsum S X t ht)
  rw [he]
  apply Measurable.tsum
  intro j
  exact measurable_const.ite (S.measurable_le g n j t) measurable_const

variable (A:HuangCarrierGeometry G H)
  (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (W:WP.V5.Local.WPSource.ClassicalWPSource B)(hGraph:SourceGraphCertificates W)

/-- Literal NN-valued count, retaining full multiplicity and residual modes.
No toReal totalization can hide an infinite count. -/
def actualPrefixCount (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0))(t:ℝ) : ENNReal:=
  ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e | e.val ≤ t}

/-- The ORIGINAL all-n tail estimate as an uninhabited OWN target. Constants
may be chosen positive and t0<quarter by harmless enlargement/shrinking of the
source's existential constants. No normal source record gets a result field. -/
def ActualLowEnergyTailTarget : Prop:=
  ∃t0:ℝ,0 < t0 ∧ t0 < 1/4 ∧ ∀alpha:ℝ,0 < alpha→∃C:ℝ,0 < C ∧ ∃n0:ℕ,
    ∀(g n:ℕ)(hs:WP.Stable g n),(g:ℝ) ≤ alpha*(n:ℝ)→n0 ≤ n→
      ∀t:ℝ,0 < t→t ≤ t0→
        (∫⁻X:G.Moduli g n (fun _=>0),actualPrefixCount A B W hGraph g n hs X t
          ∂wpProbability G g n) ≤ ENNReal.ofReal (C*(n:ℝ)*Real.sqrt t)

lemma actual_prefix_measurable (RH:HuangSpectralRealization G H A S)
    (g n:ℕ)(hs:WP.Stable g n)(t:ℝ)(ht:t < 1/4) :
    Measurable (fun X:G.Moduli g n (fun _=>0)=>actualPrefixCount A B W hGraph g n hs X t) := by
  have he:(fun X:G.Moduli g n (fun _=>0)=>actualPrefixCount A B W hGraph g n hs X t)=
      (fun X=>sourceEnergyMeasure S X {e | e.val ≤ t}):=by
    funext X
    exact congrArg (fun mu:Measure ActualOperator.LowEnergy=>mu {e | e.val ≤ t})
      (actual_lowEnergyMeasure_eq_source S A RH B W hGraph g n hs X)
  rw [he]
  exact source_prefix_measurable S g n t ht

end WP.V5.Spectral.LowEnergyTailTransfer
