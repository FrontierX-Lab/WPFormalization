import Papers.WP.Proof.Coefficients.V5FixedGenusCap.Critical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.SphereCap
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.FixedGenusParent
open WP.V5.Stage1.FixedGenusTails WP.V5.Stage1.CapProductTails

lemma uniform_mul_scalar {α:Type*}(S:Set α)(q:ℕ→α→ℝ)(b:α→ℝ)
 (v:ℕ→ℝ)(r B:ℝ)(hB:0≤B)(hb:∀x∈S,|b x|≤B)
 (hq:TendstoUniformlyOn q b atTop S)(hv:Tendsto v atTop (𝓝 r)):
 TendstoUniformlyOn (fun n x=>q n x*v n) (fun x=>b x*r) atTop S:=by
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 let delta:=eps/(2*(|r|+B+1))
 have hdelta:0<delta:=div_pos heps (by positivity)
 have hqe:=Metric.tendstoUniformlyOn_iff.mp hq delta hdelta
 have hve:∀ᶠn in atTop,|v n-r|<delta:=by
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hv delta hdelta
 have hvb:∀ᶠn in atTop,|v n|≤|r|+1:=
  (hv.abs.eventually (eventually_lt_nhds (lt_add_one _))).mono (fun _ h=>h.le)
 filter_upwards [hqe,hve,hvb] with n hn hnv hnb
 intro x hx
 have hdiff:|q n x-b x|<delta:=by simpa only [Real.dist_eq,abs_sub_comm] using hn x hx
 have he:|q n x*v n-b x*r|≤|v n| *|q n x-b x|+|b x| *|v n-r|:=by
  have hh:q n x*v n-b x*r=v n*(q n x-b x)+b x*(v n-r):=by ring
  rw [hh]
  simpa only [abs_mul] using abs_add_le (v n*(q n x-b x)) (b x*(v n-r))
 have hle:|q n x*v n-b x*r|≤(|r|+B+1)*delta:=by
  calc
   _≤|v n| *|q n x-b x|+|b x| *|v n-r|:=he
   _≤(|r|+1)*delta+B*delta:=add_le_add
    (mul_le_mul hnb hdiff.le (abs_nonneg _) (by positivity))
    (mul_le_mul (hb x hx) hnv.le (abs_nonneg _) hB)
   _=_:=by ring
 have hsmall:(|r|+B+1)*delta<eps:=by
  dsimp [delta]
  have hd:|r|+B+1≠0:=by positivity
  field_simp
  linarith
 simpa only [Real.dist_eq,abs_sub_comm] using hle.trans_lt hsmall

/-- One actual same-genus MZ constant controls the physical bounded-boundary
critical tails, before ALL fixed marking orders and length boxes. This
includes the sphere p=1 and p=2 negative powers exactly. -/
theorem actual_boundary_critical_tail_uniform (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g:ℕ):
 ∃C:ℝ,0<C ∧
  (∀p:ℕ,Tendsto (fun n:ℕ=>realCoeff (iteratedDeriv p (Phi P g)) n*xCritical^n/
    Real.rpow ((n:ℝ)+1) ((5*(g:ℝ)-5)/2+p-1)) atTop (𝓝 (C/xCritical^p))) ∧
  ∀p:ℕ,1≤p→∀L0:ℝ,0≤L0→
 TendstoUniformlyOn
  (fun n:ℕ=>fun L:Fin p→ℝ=>boundaryCoefficient P G g p L n*xCritical^n/
    Real.rpow ((n:ℝ)+1) ((5*(g:ℝ)-5)/2+p-1))
  (fun L=>(C/xCritical^p)*(∏i,boundaryFactor y₀ (L i)))
  atTop {L|∀i,L i∈Icc (0:ℝ) L0}:=by
 obtain ⟨C,hC,hLim⟩:=numerical_all_markings_common_constant P G g
 refine ⟨C,hC,hLim,?_⟩
 intro p hp L0 hL0
 let q:=fun (n:ℕ)(L:Fin p→ℝ)=>boundaryCoefficient P G g p L n/
  realCoeff (iteratedDeriv p (Phi P g)) n
 let v:=fun n:ℕ=>realCoeff (iteratedDeriv p (Phi P g)) n*xCritical^n/
    Real.rpow ((n:ℝ)+1) ((5*(g:ℝ)-5)/2+p-1)
 obtain ⟨B,hB,hProd⟩:=boundaryFactor_product_uniform_compact_bound p L0
 have hprod:∀L∈{L:Fin p→ℝ|∀i,L i∈Icc (0:ℝ) L0},
   |∏i,boundaryFactor y₀ (L i)|≤B:=by
  intro L hL
  rw [abs_of_nonneg (Finset.prod_nonneg (fun i _=>(boundaryFactor_pos y₀ (L i)).le))]
  exact hProd y₀ ⟨y₀_pos.le,le_rfl⟩ L hL
 have h:=uniform_mul_scalar _ q _ v (C/xCritical^p) B (by linarith) hprod
  (actual_fixed_genus_boundary_ratio_uniform P G g p hp L0 hL0) (hLim p)
 have hRight:=h.congr_right (fun L _=>mul_comm _ _)
 apply hRight.congr
 filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
 intro L _
 have hs:Stable g (p+n):=by unfold Stable;omega
 have hv:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g (p+n) hs (by omega)
 have hcoef:realCoeff (iteratedDeriv p (Phi P g)) n≠0:=by
  rw [cusp_coefficient_geometric P G g p n hs]
  exact (div_pos hv (by positivity)).ne'
 dsimp only [q,v]
 field_simp

end WP.V5.SphereCap
