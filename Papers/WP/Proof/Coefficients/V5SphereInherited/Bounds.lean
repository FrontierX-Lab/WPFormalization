import Papers.WP.Proof.Coefficients.V5SphereCapConvolutions.Literal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.SphereInherited
open Set Filter WP WP.External
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph WP.V5.FixedGenusParent

lemma actual_shifted_marked_eventually_positive (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (g a p:ℕ):∀ᶠn:ℕ in atTop,0<realCoeff (iteratedDeriv p (Phi P g)) (n-a):=by
 obtain ⟨C,hC,hMark⟩:=actual_shifted_markings_common_constant P G g
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 filter_upwards [(hMark p a).eventually (eventually_gt_nhds (div_pos hC (pow_pos hx p)))] with n hn
 have hPower:0<Real.rpow ((n:ℝ)+1) ((5*(g:ℝ)-5)/2+p-1):=
  Real.rpow_pos_of_pos (by positivity) _
 have hProd:0<realCoeff (iteratedDeriv p (Phi P g)) (n-a)*xCritical^(n-a):=by
  simpa only [zero_mul] using (lt_div_iff₀ hPower).mp hn
 exact (mul_pos_iff_of_pos_right (pow_pos hx _)).mp hProd

lemma single_cap_value_box_bound (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (L0:ℝ)(hL0:0≤L0):∃M:ℝ,0<M ∧∀L:Fin 1→ℝ,(∀i,L i∈Icc (0:ℝ) L0)→
  0 ≤ singleBoundaryValue P G 0 1 L xCritical ∧singleBoundaryValue P G 0 1 L xCritical≤M:=by
 obtain ⟨M,hM,hB⟩:=cap_product_value_uniform_bound P G 1 (fun _=>1) (fun _=>le_rfl)
  (fun _=>by norm_num) L0 hL0
 refine ⟨M,hM,?_⟩
 intro L hL
 have hh:=hB (fun _=>L) (fun _=>hL) xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩
 simpa only [capProductValue,capProductSeries,Fin.prod_univ_one,boundarySeries,
  PowerSeries.coeff_mk,singleBoundaryValue] using hh

/-- All first-U.5 endpoint terms have one uniform bound on the whole
physical box; no positive-boundary restriction or endpoint estimate is assumed. -/
theorem sphere_product_endpoint_box_bound (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (b:ℕ)(L0:ℝ)(hL0:0≤L0):∃D:ℝ,0≤D ∧∀L:Fin b→Fin 1→ℝ,
 (∀i j,L i j∈Icc (0:ℝ) L0)→
 |∑i:Fin b,(∏t,boundaryFactor y₀ (L i t))*
  (∏j∈Finset.univ.erase i,singleBoundaryValue P G 0 1 (L j) xCritical)|≤D:=by
 obtain ⟨M,hM,hCap⟩:=single_cap_value_box_bound P G L0 hL0
 obtain ⟨J,hJ,hBoundary⟩:=boundaryFactor_product_uniform_compact_bound 1 L0
 refine ⟨(b:ℝ)*J*M^(b-1),by positivity,?_⟩
 intro L hL
 have hNon:∀i:Fin b,0≤(∏t,boundaryFactor y₀ (L i t))*
  (∏j∈Finset.univ.erase i,singleBoundaryValue P G 0 1 (L j) xCritical):=fun i=>
  mul_nonneg (Finset.prod_nonneg (fun _ _=>(boundaryFactor_pos _ _).le))
   (Finset.prod_nonneg (fun j _=>(hCap (L j) (hL j)).1))
 rw [abs_of_nonneg (Finset.sum_nonneg (fun i _=>hNon i))]
 calc
  _≤∑i:Fin b,J*M^(b-1):=by
   apply Finset.sum_le_sum
   intro i _
   have hp:(∏j∈Finset.univ.erase i,singleBoundaryValue P G 0 1 (L j) xCritical)≤M^(b-1):=by
    have hh:=Finset.prod_le_prod₀ (s:=Finset.univ.erase i)
     (fun j _=>(hCap (L j) (hL j)).1) (fun j _=>(hCap (L j) (hL j)).2)
    simpa only [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
     Fintype.card_fin] using hh
   exact mul_le_mul (hBoundary y₀ ⟨y₀_pos.le,le_rfl⟩ (L i) (hL i)) hp
    (Finset.prod_nonneg (fun j _=>(hCap (L j) (hL j)).1)) (zero_le_one.trans hJ)
  _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

/-- The second U.5 endpoint has one actual uniform bound, including its
empty cap family and zero physical boundary faces. -/
theorem sphere_mixed_endpoint_box_bound (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (b:ℕ)(L0:ℝ)(hL0:0≤L0):∃D:ℝ,0≤D ∧∀x:(Fin 2→ℝ)×(Fin b→Fin 1→ℝ),
 ((∀i,x.1 i∈Icc (0:ℝ) L0)∧(∀i j,x.2 i j∈Icc (0:ℝ) L0))→
 |(∏i,boundaryFactor y₀ (x.1 i))*capProductValue P G b (fun _=>1) x.2 xCritical|≤D:=by
 obtain ⟨M,hM,hCap⟩:=cap_product_value_uniform_bound P G b (fun _=>1) (fun _=>le_rfl)
  (fun _=>by norm_num) L0 hL0
 obtain ⟨J,hJ,hBoundary⟩:=boundaryFactor_product_uniform_compact_bound 2 L0
 refine ⟨J*M,by positivity,?_⟩
 intro x hx
 have hc:=hCap x.2 hx.2 xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩
 have hb:0≤∏i,boundaryFactor y₀ (x.1 i):=Finset.prod_nonneg (fun _ _=>(boundaryFactor_pos _ _).le)
 rw [abs_of_nonneg (mul_nonneg hb hc.1)]
 exact mul_le_mul (hBoundary y₀ ⟨y₀_pos.le,le_rfl⟩ x.1 hx.1) hc.2 hc.1 (zero_le_one.trans hJ)

end WP.V5.SphereInherited
