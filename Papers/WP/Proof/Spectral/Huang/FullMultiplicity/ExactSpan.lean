import Papers.WP.Proof.Spectral.Huang.ActualDomination.EigenspaceDomination
import Mathlib.Analysis.InnerProductSpace.Orthonormal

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
open WP.V5.Spectral.ActualDomination
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}
  (A:HuangCarrierGeometry G H)(S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
  {g n:ℕ}

abbrev ExactIndex (X:G.Moduli g n (fun _=>0))(ell:ℝ) :=
  {j:ℕ // S.positiveEigenvalue X j=some ell}

def exactVector (X:G.Moduli g n (fun _=>0))(ell:ℝ)(j:ExactIndex S X ell) :
    Lp ℂ 2 (A.ambient.model g n X).surface.area :=
  (RH.equation g n X j.val ell j.property).1.toLp (RH.eigenfunction g n X j.val)

lemma exactVector_coe (X:G.Moduli g n (fun _=>0))(ell:ℝ)(j:ExactIndex S X ell) :
    exactVector A S RH X ell j =ᵐ[(A.ambient.model g n X).surface.area]
      RH.eigenfunction g n X j.val := MemLp.coeFn_toLp _

include RH
lemma exactIndex_finite (X:G.Moduli g n (fun _=>0))(ell:ℝ)(hell:ell < 1/4) :
    Finite (ExactIndex S X ell) := by
  have hf := (RH.finite_below g n X ell hell).subset (show
    {j:ℕ | S.positiveEigenvalue X j=some ell} ⊆
      {j:ℕ | ∃z:ℝ,S.positiveEigenvalue X j=some z ∧ z ≤ ell} from
        fun j hj=>⟨ell,hj,le_rfl⟩)
  exact hf

lemma exactVector_orthonormal (X:G.Moduli g n (fun _=>0))(ell:ℝ) :
    Orthonormal ℂ (exactVector A S RH X ell) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  change (∫p,inner ℂ (exactVector A S RH X ell i p) (exactVector A S RH X ell j p) ∂(A.ambient.model g n X).surface.area)=_
  have hi:=exactVector_coe A S RH X ell i
  have hj:=exactVector_coe A S RH X ell j
  have he:(∫p,inner ℂ (exactVector A S RH X ell i p) (exactVector A S RH X ell j p)
      ∂(A.ambient.model g n X).surface.area)=
      ∫p,star (RH.eigenfunction g n X i.val p)*RH.eigenfunction g n X j.val p
      ∂(A.ambient.model g n X).surface.area := by
    apply integral_congr_ae
    filter_upwards [hi,hj] with p hip hjp
    rw [hip,hjp]
    simp only [RCLike.inner_apply,starRingEnd_apply,mul_comm]
  rw [he,RH.orthonormal g n X i.val j.val ell ell i.property j.property]
  simp only [Subtype.val_inj]

/-- The RH completeness coefficients lie in precisely this eigenvalue's
finite span, retaining every original cusp and residual mode. -/
lemma source_eigenfunction_mem_exact_span (X:G.Moduli g n (fun _=>0))(ell:ℝ)
    (hpos:0 < ell)(hquarter:ell < 1/4)
    (f:(A.ambient.model g n X).surface.Point→ℂ)
    (hf:HyperbolicL2Eigenfunction (A.ambient.model g n X).surface f ell) :
    hf.1.toLp f ∈ Submodule.span ℂ (range (exactVector A S RH X ell)) := by
  classical
  obtain ⟨c,hc,hEq⟩:=RH.eigenspace_complete g n X ell f hpos hquarter hf
  let ind:↥c.support→ExactIndex S X ell:=fun j=>⟨j.val,hc j.val j.property⟩
  let v:↥c.support→Lp ℂ 2 (A.ambient.model g n X).surface.area:=
    fun j=>exactVector A S RH X ell (ind j)
  have hMem:∀j,v j ∈ Submodule.span ℂ (range (exactVector A S RH X ell)):=
    fun j=>Submodule.subset_span ⟨ind j,rfl⟩
  have hVec:∀ᵐp ∂(A.ambient.model g n X).surface.area,∀j:↥c.support,
      v j p=RH.eigenfunction g n X j.val p:=by
    apply ae_all_iff.mpr
    intro j
    exact exactVector_coe A S RH X ell (ind j)
  have hSum:(fun p=>∑j:↥c.support,c j.val*(v j p)) =ᵐ[(A.ambient.model g n X).surface.area]
      fun p=>∑j:↥c.support,c j.val*RH.eigenfunction g n X j.val p:=by
    filter_upwards [hVec] with p hp
    exact Finset.sum_congr rfl (fun j _=>congrArg (fun z:ℂ=>c j.val*z) (hp j))
  have hEq':f =ᵐ[(A.ambient.model g n X).surface.area]
      fun p=>∑j:↥c.support,c j.val*RH.eigenfunction g n X j.val p:=by
    apply hEq.trans
    exact Filter.Eventually.of_forall (fun p=>
      (Finset.sum_coe_sort c.support (fun j=>c j*RH.eigenfunction g n X j p)).symm)
  exact toLp_mem_of_ae_finite_sum _ _ v (fun j=>c j.val) hMem f hf.1 (hEq'.trans hSum.symm)

variable (B:SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)

lemma actual_eigenvector_mem_exact_span (g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(ell:ℝ)(hpos:0 < ell)(hquarter:ell < 1/4)
    (x:ActualPDE.L2Space (sourceLift W g n hs X).group)
    (hx:x ∈ eigenspace (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) ell) :
    sourceL2Map (A.ambient.model g n X).surface (A.complete_domain g n X) (B.regularity g n hs X)
      (sourceLift W g n hs X) (B.geometry g n hs X) (B.areaCompatibility g n hs X) x ∈
      Submodule.span ℂ (range (exactVector A S RH X ell)) := by
  let l:=sourceLift W g n hs X
  have hPDE:x ∈ ActualPDE.eigenL2Vectors l.group ell:=by
    rw [←ActualOperator.eigenspace_carrier_eq_pde l.group (hGraph g n hs X) ell]
    exact hx
  obtain ⟨f,hf,hfx⟩:=hPDE
  rw [←hfx,sourceL2Map_toLp]
  exact source_eigenfunction_mem_exact_span A S RH X ell hpos hquarter
    (sourceRepresentative (A.ambient.model g n X).surface (A.complete_domain g n X)
      (B.regularity g n hs X) l f)
    (actual_eigensection_source_pde (A.ambient.model g n X).surface (A.complete_domain g n X)
      (B.regularity g n hs X) l (B.geometry g n hs X) (B.areaCompatibility g n hs X) ell f hf)

end WP.V5.Spectral.FullMultiplicity
