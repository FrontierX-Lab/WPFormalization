import Papers.WP.Proof.Coefficients.V5SphereCapConvolutions.Mixed
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Cap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.SphereCap
open WP WP.External WP.RandomGeometry WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Local.SphereFamily WP.V5.CoefficientsVolume.PlanarCap WP.Task2.CoefficientsWindows

/-- Appendix O's first complete sphere convolution, with the endpoint
values identified with the literal paper K_xc, not a formal-series model. -/
theorem actual_sphere_cap_product_source_uniform (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(b:ℕ)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn
  (fun n:ℕ=>fun L:Fin b→Fin 1→ℝ=>
   PowerSeries.coeff n (∏i,boundarySeries P G 0 1 (L i))/
     realCoeff (iteratedDeriv 1 (Phi P 0)) n)
  (fun L=>∑i:Fin b,boundaryFactor y₀ (L i 0)*
    (∏j∈Finset.univ.erase i,(planarCapSeries P G (L j 0) xCritical).re))
  atTop {L|∀i j,L i j∈Icc (0:ℝ) L0}:=by
 apply (actual_sphere_cap_product_uniform P G b L0 hL0).congr_right
 intro L hL
 have hv(i:Fin b):singleBoundaryValue P G 0 1 (L i) xCritical=
   (planarCapSeries P G (L i 0) xCritical).re:=
  (actual_one_slot_cap_hasSum_closed P G 1 rfl (L i) (fun j=>(hL i j).1)
   xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩).tsum_eq
 simp only [hv,Fin.prod_univ_one]

/-- Appendix O's second complete sphere convolution: literal K2 times
ANY finite K1 family, same parent Phi_0'', full original endpoint factors. -/
theorem actual_sphere_mixed_cap_source_uniform (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(b:ℕ)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn
  (fun n:ℕ=>fun x:(Fin 2→ℝ)×(Fin b→Fin 1→ℝ)=>
   PowerSeries.coeff n (boundarySeries P G 0 2 x.1*capProductSeries P G b (fun _=>1) x.2)/
    realCoeff (iteratedDeriv 2 (Phi P 0)) n)
  (fun x=>(∏i,boundaryFactor y₀ (x.1 i))*
    (∏j,(planarCapSeries P G (x.2 j 0) xCritical).re))
  atTop {x| (∀i,x.1 i∈Icc (0:ℝ) L0) ∧ (∀i j,x.2 i j∈Icc (0:ℝ) L0)}:=by
 apply (actual_sphere_mixed_cap_uniform P G b L0 hL0).congr_right
 intro x hx
 dsimp only
 exact congrArg (fun z:ℝ=>(∏i,boundaryFactor y₀ (x.1 i))*z)
  (actual_cap_product_is_planar_closed P G b (fun _=>1) (fun _=>rfl) x.2
   (fun i j=>(hx.2 i j).1) xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩)

lemma actual_single_cap_critical_pos (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (L:Fin 1→ℝ)(hL:∀i,0≤L i):0<(planarCapSeries P G (L 0) xCritical).re:=by
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 have hSum:=actual_one_slot_cap_hasSum_closed P G 1 rfl L hL xCritical ⟨hx.le,le_rfl⟩
 have hSlot:(⟨0,by omega⟩:Fin 1)=0:=Subsingleton.elim _ _
 rw [hSlot] at hSum
 have hnon(n:ℕ):0≤boundaryCoefficient P G 0 1 L n*xCritical^n:=
  mul_nonneg (boundary_coefficient_sandwich P G 0 1 le_rfl L hL n).1 (pow_pos hx _).le
 have hs:Stable 0 (1+2):=by norm_num [Stable]
 have hv:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (1+2) hs (by omega)
 have hBase:0<realCoeff (iteratedDeriv 1 (Phi P 0)) 2:=by
  rw [cusp_coefficient_geometric P G 0 1 2 hs]
  exact div_pos hv (by positivity)
 have hbc:0<boundaryCoefficient P G 0 1 L 2:=
  hBase.trans_le (boundary_coefficient_sandwich P G 0 1 le_rfl L hL 2).2.1
 have ht:0<boundaryCoefficient P G 0 1 L 2*xCritical^2:=mul_pos hbc (pow_pos hx _)
 exact ht.trans_le (by simpa only [hSum.tsum_eq] using
  hSum.summable.le_tsum 2 (fun n _=>hnon n))

/-- Source asymptotic equivalence itself, in quotient-to-one form. The
positive endpoint constant is DERIVED from actual WP positivity, not added
as a premise. The finite family is nonempty as in the displayed first law. -/
theorem actual_sphere_cap_product_asymptotic (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(b:ℕ)(hb:0<b)(L0:ℝ)(hL0:0≤L0)
 (L:Fin b→Fin 1→ℝ)(hL:∀i j,L i j∈Icc (0:ℝ) L0):
 Tendsto (fun n:ℕ=>PowerSeries.coeff n (∏i,boundarySeries P G 0 1 (L i))/
  (realCoeff (iteratedDeriv 1 (Phi P 0)) n*
   (∑i:Fin b,boundaryFactor y₀ (L i 0)*
    (∏j∈Finset.univ.erase i,(planarCapSeries P G (L j 0) xCritical).re)))) atTop (𝓝 1):=by
 let C:ℝ:=∑i:Fin b,boundaryFactor y₀ (L i 0)*
    (∏j∈Finset.univ.erase i,(planarCapSeries P G (L j 0) xCritical).re)
 have hTerm(i:Fin b):0<boundaryFactor y₀ (L i 0)*
    (∏j∈Finset.univ.erase i,(planarCapSeries P G (L j 0) xCritical).re):=
  mul_pos (boundaryFactor_pos _ _) (Finset.prod_pos (fun j _=>actual_single_cap_critical_pos P G
   (L j) (fun t=>(hL j t).1)))
 let i:Fin b:=⟨0,hb⟩
 have hC:0<C:=(hTerm i).trans_le (Finset.single_le_sum (fun j _=>(hTerm j).le) (Finset.mem_univ i))
 have h:=(actual_sphere_cap_product_source_uniform P G b L0 hL0).tendsto_at hL
 have ht:=h.div_const C
 simpa only [C,div_div,div_self hC.ne'] using ht

/-- The mixed source asymptotic equivalence, including an empty cap
family. Its strictly positive constant is actual, with no positivity field. -/
theorem actual_sphere_mixed_cap_asymptotic (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(b:ℕ)(L0:ℝ)(hL0:0≤L0)
 (x:(Fin 2→ℝ)×(Fin b→Fin 1→ℝ))
 (hL:(∀i,x.1 i∈Icc (0:ℝ) L0) ∧ (∀i j,x.2 i j∈Icc (0:ℝ) L0)):
 Tendsto (fun n:ℕ=>
   PowerSeries.coeff n (boundarySeries P G 0 2 x.1*capProductSeries P G b (fun _=>1) x.2)/
    (realCoeff (iteratedDeriv 2 (Phi P 0)) n*
     ((∏i,boundaryFactor y₀ (x.1 i))*(∏j,(planarCapSeries P G (x.2 j 0) xCritical).re))))
   atTop (𝓝 1):=by
 let C:ℝ:=(∏i,boundaryFactor y₀ (x.1 i))*(∏j,(planarCapSeries P G (x.2 j 0) xCritical).re)
 have hC:0<C:=mul_pos (Finset.prod_pos (fun i _=>boundaryFactor_pos _ _))
  (Finset.prod_pos (fun j _=>actual_single_cap_critical_pos P G (x.2 j) (fun t=>(hL.2 j t).1)))
 have h:=(actual_sphere_mixed_cap_source_uniform P G b L0 hL0).tendsto_at hL
 have ht:=h.div_const C
 simpa only [C,div_div,div_self hC.ne'] using ht

end WP.V5.SphereCap
