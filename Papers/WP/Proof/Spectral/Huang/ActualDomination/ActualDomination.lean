import Papers.WP.Proof.Spectral.Huang.ActualDomination.EigenspaceDomination
import Papers.WP.Proof.Spectral.CriticalMatching.ActualTruncatedCount
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualDomination
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CriticalMatching
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
  (B:SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)(S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)

include RH

/-- Every vector in the literal full positive actual window maps injectively
into the finite RH SAME-source span. Full eigenvalue multiplicity is bounded
by a derived finite cardinality, not an enumeration or matching field. -/
theorem actual_window_finrank_le_huang_count (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(t:ℝ)(ht:t < 1/4) :
    Module.finrank ℂ (actualWindowSpace (sourceLift W g n hs X).group (hGraph g n hs X) t) ≤
      huangPositiveCount S X t := by
  classical
  let F:QuotientSurface:=(A.ambient.model g n X).surface
  let hc:=A.complete_domain g n X
  let h:=B.regularity g n hs X
  let l:=sourceLift W g n hs X
  let hΓ:=B.geometry g n hs X
  let ha:=B.areaCompatibility g n hs X
  let M:=sourceL2Map F hc h l hΓ ha
  let I:=HuangPositiveIndex S X t
  let _ : Fintype I:=(RH.finite_below g n X t ht).fintype
  let v:I→Lp ℂ 2 F.area:=huangIndexVector A S RH X t
  let V:=actualWindowSpace l.group (hGraph g n hs X) t
  have hSpan:∀x∈V,M x ∈ Submodule.span ℂ (range v):=by
    have hSub:V ≤ (Submodule.span ℂ (range v)).comap M.toLinearMap:=by
      change (⨆e:{e:ActualOperator.LowEnergy // 0 < e.val ∧ e.val ≤ t},
        eigenspace (ActualOperator.laplacian l.group (hGraph g n hs X)) e.val.val) ≤ _
      refine iSup_le fun e=>?_
      intro x hx
      change M x ∈ Submodule.span ℂ (range v)
      exact actual_eigenvector_mem_huang_span A B W hGraph S RH g n hs X e.val.val t
        e.property.1 e.val.property.2 e.property.2 x hx
    exact fun x hx=>hSub hx
  have hdim:=finrank_le_of_image_mem_finite_span M.toLinearMap M.injective V v hSpan
  change Module.finrank ℂ V ≤ Nat.card I
  rw [Nat.card_eq_fintype_card]
  exact hdim

/-- The actual closed-operator positive count is bounded by the RH count on
THE SAME original surface. This is an OWN finite-dimensional consequence of
same-cover PDE/area transport and RH completeness, not a normal input field.
There is no reverse C2 maximal-domain premise and no mean/limit assumption. -/
theorem actual_low_measure_le_huang_count (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(t:ℝ)(ht:t < 1/4) :
    ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e | e.val ≤ t} ≤
      (huangPositiveCount S X t:ENNReal) := by
  rw [actualLowMeasure_window_eq_finrank]
  exact_mod_cast actual_window_finrank_le_huang_count A B W hGraph S RH g n hs X t ht

end WP.V5.Spectral.ActualDomination
