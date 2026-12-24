import Papers.WP.Proof.Spectral.Huang.FullMultiplicity.Multiplicity
import Papers.WP.Proof.Spectral.V5LowEnergyCarrier
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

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
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(S:SpectralGeometry H){g n:ℕ}

abbrev SubquarterIndex (X:G.Moduli g n (fun _=>0)) :=
  {j:ℕ // ∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ ell < 1/4}

def indexEnergy (X:G.Moduli g n (fun _=>0))(j:SubquarterIndex S X) : ActualOperator.LowEnergy :=
  ⟨Classical.choose j.property,
    (S.positive X j.val _ (Classical.choose_spec j.property).1).le,
    (Classical.choose_spec j.property).2⟩

lemma indexEnergy_spec (X:G.Moduli g n (fun _=>0))(j:SubquarterIndex S X) :
    S.positiveEigenvalue X j.val=some (indexEnergy S X j).val :=
  (Classical.choose_spec j.property).1

lemma indexEnergy_positive (X:G.Moduli g n (fun _=>0))(j:SubquarterIndex S X) :
    0 < (indexEnergy S X j).val := S.positive X j.val _ (indexEnergy_spec S X j)

lemma indexEnergy_eq (X:G.Moduli g n (fun _=>0))(j:SubquarterIndex S X)
    (e:ActualOperator.LowEnergy)(he:S.positiveEigenvalue X j.val=some e.val) :
    indexEnergy S X j=e := by
  apply Subtype.ext
  exact Option.some.inj ((indexEnergy_spec S X j).symm.trans he)

/-- Every original repeated index is retained; indices are grouped only by
their literal physical energy, with no simplicity or cusp-spectrum filter. -/
def indexFiberEquiv (X:G.Moduli g n (fun _=>0))(e:ActualOperator.LowEnergy) :
    ((indexEnergy S X) ⁻¹' {e}) ≃ ExactIndex S X e.val where
  toFun j:=⟨j.val.val,by
    have hj:indexEnergy S X j.val=e:=j.property
    simpa only [hj] using indexEnergy_spec S X j.val⟩
  invFun j:=⟨⟨j.val,e.val,j.property,e.property.2⟩,indexEnergy_eq S X _ e j.property⟩
  left_inv j:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv j:=by apply Subtype.ext;rfl

/-- The original positive subquarter RH catalogue as a measure. This is a
constructed sum of Dirac masses, not a spectral matching assumption. -/
def sourceEnergyMeasure (X:G.Moduli g n (fun _=>0)) : Measure ActualOperator.LowEnergy :=
  Measure.sum (fun j:SubquarterIndex S X=>Measure.dirac (indexEnergy S X j))

variable (A:HuangCarrierGeometry G H)(RH:HuangSpectralRealization G H A S)
  (B:SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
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

end WP.V5.Spectral.FullMultiplicity
