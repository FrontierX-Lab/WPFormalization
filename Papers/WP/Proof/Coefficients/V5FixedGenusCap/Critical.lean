import Papers.WP.Proof.Coefficients.V5FixedGenusCap.Bound
import Papers.WP.Proof.Coefficients.V5FixedGenusCap.Tannery
import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.CapValue

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.FixedGenusCap
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.FixedGenusParent

/-- Each fixed cap degree has the SAME critical root limit. This statement
retains the true finite truncation and holds even in genus zero; only its
ALL-degree domination requires positive genus. -/
theorem actual_root_term_uniform_tendsto (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g a c:ℕ)(hc:1≤c)(L0:ℝ)(hL0:0≤L0)(j:ℕ):
 TendstoUniformlyOn (fun n:ℕ=>fun L:Fin c→ℝ=>if a+j≤n then
  boundaryCoefficient P G g c L (n-(a+j))/realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/
    (n:ℝ)^(c-1)/xCritical^j else 0)
  (fun L=>xCritical^((a:ℤ)-(c:ℤ))*(∏i,boundaryFactor y₀ (L i)))
  atTop {L|∀i,L i∈Icc (0:ℝ) L0}:=by
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 have hPow:xCritical^(((a+j:ℕ):ℤ)-(c:ℤ))/xCritical^j=
   xCritical^((a:ℤ)-(c:ℤ)):=by
  rw [←zpow_natCast xCritical j,←zpow_sub₀ hx.ne']
  congr 1
  push_cast
  ring
 have hBase:=actual_fixed_genus_boundary_parent_uniform P G g (a+j) c hc L0 hL0
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 have hdelta:0<eps*xCritical^j:=mul_pos heps (pow_pos hx _)
 have he:=Metric.tendstoUniformlyOn_iff.mp hBase (eps*xCritical^j) hdelta
 filter_upwards [he,eventually_ge_atTop (a+j)] with n hn hnj
 intro L hL
 rw [ite_eq_left hnj]
 have h:|boundaryCoefficient P G g c L (n-(a+j))/realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/
    (n:ℝ)^(c-1)-xCritical^(((a+j:ℕ):ℤ)-(c:ℤ))*(∏i,boundaryFactor y₀ (L i))|<
    eps*xCritical^j:=by simpa only [Real.dist_eq,abs_sub_comm] using hn L hL
 have hdiff:|boundaryCoefficient P G g c L (n-(a+j))/realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/
    (n:ℝ)^(c-1)/xCritical^j-
    xCritical^((a:ℤ)-(c:ℤ))*(∏i,boundaryFactor y₀ (L i))|<eps:=by
  rw [←hPow,div_mul_eq_mul_div,←sub_div,abs_div,abs_of_pos (pow_pos hx _)]
  exact (div_lt_iff₀ (pow_pos hx _)).mpr h
 simpa only [Real.dist_eq,abs_sub_comm] using hdiff

/-- The original convolution is a literal finite-support ALL-degree sum;
critical cap weights cancel against the root factor exactly. -/
lemma actual_root_cap_tsum_eq (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (g a c n:ℕ)(hna:a≤n)(L:Fin c→ℝ)(B:PowerSeries ℝ):
 (∑'j:ℕ,(if a+j≤n then boundaryCoefficient P G g c L (n-(a+j))/
   realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(c-1)/xCritical^j else 0)*
   (PowerSeries.coeff j B*xCritical^j))=
 PowerSeries.coeff (n-a) (B*boundarySeries P G g c L)/
   realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(c-1):=by
 classical
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 rw [tsum_eq_sum (s:=Finset.range (n-a+1)) (fun j hj=>by
  have hnj:¬a+j≤n:=by simp only [Finset.mem_range] at hj;omega
  simp only [ite_eq_right hnj,zero_mul])]
 rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
  Finset.sum_div,Finset.sum_div]
 apply Finset.sum_congr rfl
 intro j hj
 have hnj:a+j≤n:=by have:=Finset.mem_range.mp hj;omega
 have hSub:n-(a+j)=n-a-j:=by omega
 rw [ite_eq_left hnj,hSub,boundarySeries,PowerSeries.coeff_mk]
 have hp:xCritical^j≠0:=pow_ne_zero _ hx.ne'
 field_simp

end WP.V5.FixedGenusCap
