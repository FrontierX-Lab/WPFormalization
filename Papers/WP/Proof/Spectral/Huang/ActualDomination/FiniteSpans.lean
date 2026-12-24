import Papers.WP.Proof.Spectral.Huang.ActualDomination.L2Transport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uΩ
namespace WP.V5.Spectral.ActualDomination
open Set MeasureTheory WP.External

lemma toLp_mem_of_ae_finite_sum {Ω:Type uΩ}[MeasurableSpace Ω](μ:Measure Ω)
    {ι:Type*}[Fintype ι](U:Submodule ℂ (Lp ℂ 2 μ))
    (v:ι→Lp ℂ 2 μ)(c:ι→ℂ)(hv:∀i,v i ∈ U)
    (f:Ω→ℂ)(hf:MemLp f 2 μ)
    (he:f =ᵐ[μ] fun x=>∑i,c i*(v i x)) : hf.toLp f ∈ U := by
  classical
  let z:Lp ℂ 2 μ:=∑i,c i • v i
  have hz:z ∈ U:=Submodule.sum_mem U (fun i _=>U.smul_mem (c i) (hv i))
  have hsmul:∀ᵐx ∂μ,∀i:ι,(c i • v i:Lp ℂ 2 μ) x=c i*(v i x):=by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (c i) (v i)] with x hx
    simpa only [Pi.smul_apply,smul_eq_mul] using hx
  have hco:z =ᵐ[μ] fun x=>∑i,(c i • v i:Lp ℂ 2 μ) x:=
    Lp.coeFn_fun_finsetSum Finset.univ (fun i=>c i • v i)
  have hco':z =ᵐ[μ] fun x=>∑i,c i*(v i x):=by
    apply hco.trans
    filter_upwards [hsmul] with x hx
    exact Finset.sum_congr rfl (fun i _=>hx i)
  have hEq:hf.toLp f=z:=Lp.ext (hf.coeFn_toLp.trans (he.trans hco'.symm))
  exact hEq.symm ▸ hz

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
  (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S){g n:ℕ}

abbrev HuangPositiveIndex (X:G.Moduli g n (fun _=>0))(t:ℝ) :=
  {j:ℕ // ∃ell:ℝ,S.positiveEigenvalue X j=some ell ∧ ell ≤ t}

def huangIndexVector (X:G.Moduli g n (fun _=>0))(t:ℝ)(j:HuangPositiveIndex S X t) :
    Lp ℂ 2 (A.ambient.model g n X).surface.area :=
  let ell:=Classical.choose j.property
  let hj: S.positiveEigenvalue X j.val=some ell:=(Classical.choose_spec j.property).1
  (RH.equation g n X j.val ell hj).1.toLp (RH.eigenfunction g n X j.val)

lemma huangIndexVector_coe (X:G.Moduli g n (fun _=>0))(t:ℝ)(j:HuangPositiveIndex S X t) :
    huangIndexVector A S RH X t j =ᵐ[(A.ambient.model g n X).surface.area]
      RH.eigenfunction g n X j.val := by
  delta huangIndexVector
  exact MemLp.coeFn_toLp _

/-- RH's ordinary SAME-source eigenspace completeness genuinely supplies a
finite span. This is derived from its actual C2 PDE, not from an eigenvalue-list
ordering or a new multiplicity/count identity field. -/
theorem source_eigenfunction_mem_huang_span (X:G.Moduli g n (fun _=>0))
    (ell t:ℝ)(hpos:0 < ell)(hquarter:ell < 1/4)(hlt:ell ≤ t)
    (f:(A.ambient.model g n X).surface.Point→ℂ)
    (hf:HyperbolicL2Eigenfunction (A.ambient.model g n X).surface f ell) :
    hf.1.toLp f ∈ Submodule.span ℂ (range (huangIndexVector A S RH X t)) := by
  classical
  obtain ⟨c,hc,hEq⟩:=RH.eigenspace_complete g n X ell f hpos hquarter hf
  let ind:↥c.support→HuangPositiveIndex S X t:=
    fun j=>⟨j.val,ell,hc j.val j.property,hlt⟩
  let v:↥c.support→Lp ℂ 2 (A.ambient.model g n X).surface.area:=
    fun j=>huangIndexVector A S RH X t (ind j)
  have hMem:∀j,v j ∈ Submodule.span ℂ (range (huangIndexVector A S RH X t)):=
    fun j=>Submodule.subset_span ⟨ind j,rfl⟩
  have hVec:∀ᵐp ∂(A.ambient.model g n X).surface.area,∀j:↥c.support,
      v j p=RH.eigenfunction g n X j.val p:=by
    apply ae_all_iff.mpr
    intro j
    exact huangIndexVector_coe A S RH X t (ind j)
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

end WP.V5.Spectral.ActualDomination
