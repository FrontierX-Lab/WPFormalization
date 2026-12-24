import Papers.WP.Proof.Coefficients.V5FixedGenusParent.Boundary

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.FixedGenusParent
open WP WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.BoundaryGraph

/-- Actual fixed-genus root with arbitrary fixed physical boundary box:
ONE common threshold precedes ALL lengths. Includes the sphere's two
unstable marked types after their finite prefix, c=1/2, and a=0/1. No
cap product, graph or source moment limit is assumed. -/
theorem actual_fixed_genus_boundary_parent_uniform (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g a c:ℕ)(hc:1≤c)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun L:Fin c→ℝ=>boundaryCoefficient P G g c L (n-a)/
   realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(c-1))
  (fun L=>xCritical^((a:ℤ)-(c:ℤ))*(∏i,boundaryFactor y₀ (L i)))
  atTop {L|∀i,L i∈Icc (0:ℝ) L0}:=by
 let R:ℝ:=xCritical^((a:ℤ)-(c:ℤ))
 let r:ℕ→ℝ:=fun n=>realCoeff (iteratedDeriv c (Phi P g)) (n-a)/
  realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(c-1)
 let q:=fun(n:ℕ)(L:Fin c→ℝ)=>boundaryCoefficient P G g c L (n-a)/
  realCoeff (iteratedDeriv c (Phi P g)) (n-a)
 let b:=fun L:Fin c→ℝ=>∏i,boundaryFactor y₀ (L i)
 have hR:Tendsto r atTop (𝓝 R):=actual_fixed_genus_marked_parent_ratio P G g a c hc
 have hB:=actual_fixed_genus_boundary_ratio_uniform P G g c hc L0 hL0
 have hQ:TendstoUniformlyOn q b atTop {L|∀i,L i∈Icc (0:ℝ) L0}:=by
  intro U hU
  exact (tendsto_sub_atTop_nat a).eventually (hB U hU)
 obtain ⟨B,hB1,hBB⟩:=boundaryFactor_product_uniform_compact_bound c L0
 have hBP:0<B:=by linarith
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 let delta:=eps/(2*(|R| + B+1))
 have hdelta:0<delta:=div_pos heps (by positivity)
 have hRErr:∀ᶠn in atTop,|r n-R|<delta:=by
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hR) delta hdelta
 have hQErr:∀ᶠn in atTop,∀L∈{L:Fin c→ℝ|∀i,L i∈Icc (0:ℝ) L0},|q n L-b L|<delta:=by
  simpa only [Real.dist_eq,abs_sub_comm] using Metric.tendstoUniformlyOn_iff.mp hQ delta hdelta
 have hRBound:∀ᶠn in atTop,|r n|≤|R| + 1:=
  (hR.abs.eventually (eventually_lt_nhds (lt_add_one _))).mono (fun _ h=>h.le)
 filter_upwards [hRErr,hQErr,hRBound,eventually_ge_atTop (a+3),
  actual_parent_coefficient_eventually_positive P G g] with n hr hq hrr hna hp
 intro L hL
 have hSub:3≤n-a:=by omega
 have hs:Stable g (c+(n-a)):=by unfold Stable;omega
 have hv:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g (c+(n-a)) hs (by omega)
 have hcoef:realCoeff (iteratedDeriv c (Phi P g)) (n-a)≠0:=by
  rw [cusp_coefficient_geometric P G g c (n-a) hs]
  exact (div_pos hv (by positivity)).ne'
 have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
 have he:boundaryCoefficient P G g c L (n-a)/realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(c-1)=q n L*r n:=by
  dsimp only [q,r]
  field_simp
 have hb:|b L|≤B:=by
  rw [abs_of_nonneg (by dsimp [b];exact Finset.prod_nonneg (fun i _=>(boundaryFactor_pos y₀ (L i)).le))]
  exact hBB y₀ ⟨y₀_pos.le,le_rfl⟩ L hL
 have hErr:|q n L*r n-R*b L|≤|r n| * |q n L-b L| + |b L| * |r n-R|:=by
  have heq:q n L*r n-R*b L=r n*(q n L-b L)+b L*(r n-R):=by ring
  rw [heq]
  simpa only [abs_mul] using abs_add_le (r n*(q n L-b L)) (b L*(r n-R))
 have hLe:|q n L*r n-R*b L|≤(|R| + B+1)*delta:=by
  calc
   _≤|r n| * |q n L-b L| + |b L| * |r n-R|:=hErr
   _≤(|R| + 1)*delta+B*delta:=add_le_add
     (mul_le_mul hrr (hq L hL).le (abs_nonneg _) (by positivity))
     (mul_le_mul hb hr.le (abs_nonneg _) hBP.le)
   _=_:=by ring
 have hsmall:(|R| + B+1)*delta<eps:=by
  dsimp only [delta]
  have hpden:|R| + B+1≠0:=by positivity
  field_simp
  linarith
 have hFinal:|q n L*r n-R*b L|<eps:=hLe.trans_lt hsmall
 rw [he]
 simpa only [R,b,Real.dist_eq,abs_sub_comm] using hFinal

end WP.V5.FixedGenusParent
