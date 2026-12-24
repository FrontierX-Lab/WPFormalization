import Papers.WP.Proof.Coefficients.V5FixedGenusCap.Critical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u v
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.FixedGenusCap
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.CapProductTails

/-- Actual fixed-positive-genus leading-root factorization, uniform on the
ENTIRE physical root/cap box. It covers every fixed marking c>=1, every
fixed shift a including zero, and any finite p=1/2 cap family, including
no caps. The SAME actual parent Phi_g' is used throughout. -/
theorem actual_fixed_genus_root_cap_uniform (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g a c:ℕ)(hg:1≤g)(hc:1≤c)
 (b:ℕ)(p:Fin b→ℕ)(hp:∀i,1≤p i)(hp2:∀i,p i≤2)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn
  (fun n:ℕ=>fun x:(Fin c→ℝ)×(∀i,Fin (p i)→ℝ)=>
   PowerSeries.coeff (n-a) (capProductSeries P G b p x.2*boundarySeries P G g c x.1)/
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(c-1))
  (fun x=>xCritical^((a:ℤ)-(c:ℤ))*(∏i,boundaryFactor y₀ (x.1 i))*
    capProductValue P G b p x.2 xCritical)
  atTop {x| (∀i,x.1 i∈Icc (0:ℝ) L0) ∧ (∀i j,x.2 i j∈Icc (0:ℝ) L0)}:=by
 let S:Set ((Fin c→ℝ)×(∀i,Fin (p i)→ℝ)):=
  {x| (∀i,x.1 i∈Icc (0:ℝ) L0) ∧ (∀i j,x.2 i j∈Icc (0:ℝ) L0)}
 let R:=fun (n j:ℕ)(x:(Fin c→ℝ)×(∀i,Fin (p i)→ℝ))=>if a+j≤n then
  boundaryCoefficient P G g c x.1 (n-(a+j))/realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/
    (n:ℝ)^(c-1)/xCritical^j else 0
 let r:=fun x:(Fin c→ℝ)×(∀i,Fin (p i)→ℝ)=>
  xCritical^((a:ℤ)-(c:ℤ))*(∏i,boundaryFactor y₀ (x.1 i))
 let B:=fun (j:ℕ)(x:(Fin c→ℝ)×(∀i,Fin (p i)→ℝ))=>
  PowerSeries.coeff j (capProductSeries P G b p x.2)*xCritical^j
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 obtain ⟨C,hC,hCap⟩:=cap_product_real_majorant P G b p hp hp2 L0 hL0
 obtain ⟨D,hD,hRoot⟩:=actual_stable_root_term_uniform_bound P G g a c hg hc L0 hL0
 obtain ⟨J,hJ,hProd⟩:=boundaryFactor_product_uniform_compact_bound c L0
 let u:=fun j:ℕ=>C*powerTail (-3/2) j
 let E:ℝ:=|xCritical^((a:ℤ)-(c:ℤ))| *J
 have hu:Summable u:=(powerTail_summable (-3/2) (by norm_num)).mul_left C
 have hu0:∀j,0≤u j:=fun j=>mul_nonneg hC.le (by dsimp [powerTail];positivity)
 have hRB:∀ᶠn:ℕ in atTop,∀x∈S,∀j,‖R n j x‖≤D:=by
  filter_upwards [hRoot] with n hn
  intro x hxS j
  exact hn x.1 hxS.1 j
 have hr:∀x∈S,‖r x‖≤E:=by
  intro x hxS
  have hp0:0≤∏i,boundaryFactor y₀ (x.1 i):=
   Finset.prod_nonneg (fun i _=>(boundaryFactor_pos y₀ (x.1 i)).le)
  dsimp only [r,E]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp0]
  exact mul_le_mul_of_nonneg_left (hProd y₀ ⟨y₀_pos.le,le_rfl⟩ x.1 hxS.1) (abs_nonneg _)
 have hB:∀j x,x∈S→‖B j x‖≤u j:=by
  intro j x hxS
  have h:=hCap x.2 hxS.2 xCritical ⟨hx.le,le_rfl⟩ j
  simpa only [B,u,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
 have hR:∀j,TendstoUniformlyOn (fun n x=>R n j x) r atTop S:=by
  intro j U hU
  have h:=(actual_root_term_uniform_tendsto P G g a c hc L0 hL0 j) U hU
  filter_upwards [h] with n hn
  intro x hxS
  exact hn x.1 hxS.1
 have hErrors:=uniform_summable_root_errors S R r B u D E hD.le
  (mul_nonneg (abs_nonneg _) (by linarith)) hu hu0 hR hRB hr hB
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 have he:=Metric.tendstoUniformlyOn_iff.mp hErrors eps heps
 filter_upwards [he,hRB,eventually_ge_atTop a] with n hn hRn hna
 intro x hxS
 have hSumB:Summable (fun j=>B j x):=
  (cap_product_hasSum P G b p hp hp2 L0 hL0 x.2 hxS.2 xCritical ⟨hx.le,le_rfl⟩).summable
 have hSumR:Summable (fun j=>R n j x*B j x):=by
  apply Summable.of_norm_bounded (hu.mul_left D)
  intro j
  rw [norm_mul]
  exact mul_le_mul (hRn x hxS j) (hB j x hxS) (norm_nonneg _) hD.le
 have hSumr:Summable (fun j=>r x*B j x):=hSumB.mul_left (r x)
 have hDiff:(∑'j,(R n j x-r x)*B j x)=
   PowerSeries.coeff (n-a) (capProductSeries P G b p x.2*boundarySeries P G g c x.1)/
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(c-1)-
     r x*capProductValue P G b p x.2 xCritical:=by
  calc
   _=(∑'j,(R n j x*B j x-r x*B j x)):=tsum_congr (fun j=>by ring)
   _=(∑'j,R n j x*B j x)-(∑'j,r x*B j x):=hSumR.tsum_sub hSumr
   _=_:=by
    rw [tsum_mul_left]
    dsimp only [R,B]
    rw [actual_root_cap_tsum_eq P G g a c n hna x.1]
    rfl
 have hErr:=hn x hxS
 rw [hDiff] at hErr
 simpa only [r,Real.dist_eq,zero_sub,abs_neg,abs_sub_comm] using hErr

end WP.V5.FixedGenusCap
