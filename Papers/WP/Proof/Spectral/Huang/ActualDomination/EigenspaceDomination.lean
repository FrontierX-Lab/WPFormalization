import Papers.WP.Proof.Spectral.Huang.ActualDomination.FiniteSpans
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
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
open scoped UpperHalfPlane MatrixGroups
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
  (B:SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)(S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)

/-- A vector in the literal closed actual eigenspace is carried into the RH
finite SAME-source span by OWN PDE/area transport. Only the exact existing
ordinary smooth-representative bridge is used, never a count/mean identity. -/
theorem actual_eigenvector_mem_huang_span (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(ell t:ℝ)(hpos:0 < ell)(hquarter:ell < 1/4)(hlt:ell ≤ t)
    (x:ActualPDE.L2Space (sourceLift W g n hs X).group)
    (hx:x ∈ eigenspace (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell) :
    sourceL2Map (A.ambient.model g n X).surface (A.complete_domain g n X) (B.regularity g n hs X)
      (sourceLift W g n hs X) (B.geometry g n hs X) (B.areaCompatibility g n hs X) x ∈
      Submodule.span ℂ (range (huangIndexVector A S RH X t)) := by
  let l:=sourceLift W g n hs X
  have hPDE:x ∈ ActualPDE.eigenL2Vectors l.group ell:=by
    rw [←ActualOperator.eigenspace_carrier_eq_pde l.group (hGraph g n hs X) ell]
    exact hx
  obtain ⟨f,hf,hfx⟩:=hPDE
  rw [←hfx,sourceL2Map_toLp]
  exact source_eigenfunction_mem_huang_span A S RH X ell t hpos hquarter hlt
    (sourceRepresentative (A.ambient.model g n X).surface (A.complete_domain g n X)
      (B.regularity g n hs X) l f)
    (actual_eigensection_source_pde (A.ambient.model g n X).surface (A.complete_domain g n X)
      (B.regularity g n hs X) l (B.geometry g n hs X) (B.areaCompatibility g n hs X) ell f hf)

end WP.V5.Spectral.ActualDomination
