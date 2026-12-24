import Papers.WP.Proof.Coefficients.V5CapFunctional.Planar
import Papers.WP.Proof.Combinatorics.CapParameter.Transfer
import Papers.WP.Proof.Analysis.CriticalParameterAsymptotics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Local.SphereFamily
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.CoefficientsVolume.PlanarCap
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CapFunctional
open WP.V5.Stage1.CapParameter

/-- The actual cap series is summable AT the critical endpoint. This is
the original nonnegative coefficient series, with exact P^j/(j+2)! factors. -/
theorem cap_real_hasSum_closed (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (L x:ℝ)(hL:0≤L)(hx:x∈Icc (0:ℝ) xCritical):
    HasSum (fun j:ℕ=>capCoefficient P G L j*x^(j+2)) (planarCapSeries P G L x).re := by
  have hz:‖(x:ℂ)‖≤xCritical:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  have ht(j:ℕ):(capTerm P G L j (x:ℂ)).re=capCoefficient P G L j*x^(j+2):=by
    unfold capTerm
    rw [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  have hh:=((cap_summable P G L hL (x:ℂ) hz).hasSum).mapL Complex.reCLM
  simpa only [Complex.reCLM_apply,ht,←planarCapSeries_eq_tsum] using hh

/-- The full actual one-boundary coefficient sequence is summable on the
closed critical interval, including its two unstable zero terms. -/
theorem actual_single_cap_hasSum_closed (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (L x:ℝ)(hL:0≤L)(hx:x∈Icc (0:ℝ) xCritical):
    HasSum (fun k:ℕ=>boundaryCoefficient P G 0 1 (fun _=>L) k*x^k)
      (planarCapSeries P G L x).re := by
  have h0:=first_boundary_low_coefficients P G L 0 (by omega)
  have h1:=first_boundary_low_coefficients P G L 1 (by omega)
  have hh:HasSum (fun k:ℕ=>boundaryCoefficient P G 0 1 (fun _=>L) k*x^k)
      (planarCapSeries P G L x).re:=by
    apply (hasSum_nat_add_iff' 2).mp
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,zero_mul,add_zero,zero_add,sub_zero,
      first_boundary_cap_coefficient P G L hL] using cap_real_hasSum_closed P G L x hL hx
  exact hh

/-- SAME-G one-boundary EGF equals literal K_x also at x=xc. -/
theorem actual_single_cap_is_planar_closed (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (L x:ℝ)(hL:0≤L)(hx:x∈Icc (0:ℝ) xCritical):
    singleBoundaryValue P G 0 1 (fun _=>L) x=(planarCapSeries P G L x).re :=
  (actual_single_cap_hasSum_closed P G L x hL hx).tsum_eq

/-- Arbitrary one-slot presentation; the unique original physical slot is
explicit. -/
theorem actual_one_slot_cap_hasSum_closed (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (p:ℕ)(hp:p=1)(L:Fin p→ℝ)(hL:∀t,0≤L t)(x:ℝ)(hx:x∈Icc (0:ℝ) xCritical):
    HasSum (fun n:ℕ=>boundaryCoefficient P G 0 p L n*x^n)
      (planarCapSeries P G (L ⟨0,by omega⟩) x).re := by
  subst p
  have hconst:L=(fun _=>L 0):=by funext j;exact congrArg L (Subsingleton.elim j 0)
  have hh:=actual_single_cap_hasSum_closed P G (L 0) x (hL 0) hx
  rw [←hconst] at hh
  exact hh

/-- The literal original degree-one cap product equals the product of K_x
on the CLOSED critical interval. This includes x=xc and empty products. -/
theorem actual_cap_product_is_planar_closed (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (b:ℕ)(p:Fin b→ℕ)(hp:∀i,p i=1)(L:∀i,Fin (p i)→ℝ)
    (hL:∀i t,0≤L i t)(x:ℝ)(hx:x∈Icc (0:ℝ) xCritical):
    capProductValue P G b p L x=
      ∏i,(planarCapSeries P G (L i ⟨0,by rw [hp i];omega⟩) x).re := by
  have hs:HasSum (fun n:ℕ=>PowerSeries.coeff n (capProductSeries P G b p L)*x^n)
      (∏i,(planarCapSeries P G (L i ⟨0,by rw [hp i];omega⟩) x).re):=by
    apply formal_product_hasSum Finset.univ _ _ x hx.1
    · intro i _ n
      simpa only [boundarySeries,PowerSeries.coeff_mk] using
        (boundary_coefficient_sandwich P G 0 (p i) (by rw [hp i]) (L i) (hL i) n).1
    · intro i _
      simpa only [boundarySeries,PowerSeries.coeff_mk] using
        actual_one_slot_cap_hasSum_closed P G (p i) (hp i) (L i) (hL i) x hx
  exact hs.tsum_eq

/-- The actual saddle approaches xc as the density parameter diverges. -/
theorem physical_saddle_tendsto_critical :
    Tendsto (fun lam:ℝ=>XR (densityY lam)) atTop (𝓝 xCritical):=by
  exact WP.XR_continuous.continuousAt.tendsto.comp
    (WP.Analysis.densityY_tendsto_critical.mono_right nhdsWithin_le_nhds)

/-- The uniform critical cap limit on the ENTIRE original boundary box.
This uses the already proved dominated coefficient transfer (which also
allows arbitrarily moving lengths), rather than assuming continuity at xc. -/
theorem actual_cap_product_infinity_uniform (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (b:ℕ)(p:Fin b→ℕ)(hp:∀i,1≤p i)(hp2:∀i,p i≤2)(L0:ℝ)(hL0:0≤L0):
    TendstoUniformlyOn
      (fun (lam:ℝ) (L:∀i,Fin (p i)→ℝ)=>capProductValue P G b p L (XR (densityY lam)))
      (fun L=>capProductValue P G b p L xCritical) atTop
      {L|∀i t,L i t∈Icc (0:ℝ) L0} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  by_contra hbad
  have hex:∀A:ℝ,∃lam:ℝ,A≤lam ∧∃L:∀i,Fin (p i)→ℝ,
      (∀i t,L i t∈Icc (0:ℝ) L0) ∧
      eps≤dist (capProductValue P G b p L xCritical)
        (capProductValue P G b p L (XR (densityY lam))):=by
    simpa only [Filter.eventually_atTop,not_exists,not_forall,not_lt,not_and,
      exists_prop,Set.mem_ofPred_eq] using hbad
  choose ls hls Ls hLs herr using fun n:ℕ=>hex (n:ℝ)
  have hTop:Tendsto ls atTop atTop:=
    tendsto_atTop_mono hls tendsto_natCast_atTop_atTop
  have hxc:∀ᶠn:ℕ in atTop,XR (densityY (ls n))∈Icc (0:ℝ) xCritical:=by
    filter_upwards [hTop.eventually_gt_atTop (0:ℝ)] with n hn
    have hh:=(WP.Analysis.physicalDensitySaddle_spec (ls n/2) (by positivity)).1
    rw [show 2*(ls n/2)=ls n by ring] at hh
    exact ⟨hh.1.le,hh.2.le⟩
  have ht:=actual_cap_value_parameter_transfer P G b p hp hp2 L0 hL0 Ls hLs
    (fun n=>XR (densityY (ls n))) xCritical hxc
    ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩
    (physical_saddle_tendsto_critical.comp hTop)
  obtain ⟨n,hn⟩:=(Metric.tendsto_nhds.mp ht eps heps).exists
  apply (not_lt_of_ge (herr n))
  simpa only [Real.dist_eq,sub_zero,abs_sub_comm] using hn

/-- Literal K_x(L) converges uniformly to literal K_xc(L) over the complete
physical length box. The proved moving-parameter majorant includes xc. -/
theorem planar_cap_infinity_uniform (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (L0:ℝ)(hL0:0≤L0):
    TendstoUniformlyOn
      (fun (lam:ℝ) (L:ℝ)=>(planarCapSeries P G L (XR (densityY lam))).re)
      (fun L=>(planarCapSeries P G L xCritical).re) atTop (Icc (0:ℝ) L0) := by
  have hu:=actual_cap_product_infinity_uniform P G 1 (fun _=>1) (fun _=>le_rfl)
    (fun _=>by norm_num) L0 hL0
  have heval (L:ℝ)(hL:0≤L)(x:ℝ)(hx:x∈Icc (0:ℝ) xCritical):
      capProductValue P G 1 (fun _=>1) (fun _ _=>L) x=(planarCapSeries P G L x).re:=by
    rw [actual_cap_product_is_planar_closed P G 1 (fun _=>1) (fun _=>rfl)
      (fun _ _=>L) (fun _ _=>hL) x hx]
    simp only [Fin.prod_univ_one]
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu eps heps,eventually_gt_atTop (0:ℝ)] with lam hlam hpos
  intro L hL
  have hx:XR (densityY lam)∈Icc (0:ℝ) xCritical:=by
    have hh:=(WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
    rw [show 2*(lam/2)=lam by ring] at hh
    exact ⟨hh.1.le,hh.2.le⟩
  have hh:=hlam (fun _ _=>L) (fun _ _=>hL)
  rw [heval L hL.1 _ ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩,heval L hL.1 _ hx] at hh
  exact hh

/-- Actual boundary profile products converge uniformly at the critical Y
on every original full length box. -/
theorem boundary_product_infinity_uniform (p:ℕ)(L0:ℝ):
    TendstoUniformlyOn
      (fun (lam:ℝ) (L:Fin p→ℝ)=>∏i,boundaryFactor (densityY lam) (L i))
      (fun L=>∏i,boundaryFactor y₀ (L i)) atTop {L|∀i,L i∈Icc (0:ℝ) L0} := by
  obtain ⟨B,hB,hBound⟩:=boundaryFactor_product_uniform_compact_bound p L0
  have hBp:0<B:=zero_lt_one.trans_le hB
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  obtain ⟨delta,hd,hMod⟩:=boundaryFactor_product_uniform_relative_continuity p L0
    (eps/(2*B)) (by positivity)
  have hYlim:=WP.Analysis.densityY_tendsto_critical.mono_right nhdsWithin_le_nhds
  filter_upwards [eventually_ge_atTop (0:ℝ),Metric.tendsto_nhds.mp hYlim delta hd] with lam hlam hdist
  intro L hL
  have hY:densityY lam∈Icc (0:ℝ) y₀:=by
    have hh:=(WP.Analysis.densityY_spec lam hlam).1
    exact ⟨hh.1,hh.2.le⟩
  have hy0:y₀∈Icc (0:ℝ) y₀:=⟨WP.y₀_pos.le,le_rfl⟩
  have hh:=hMod _ hY _ hy0 L hL (by simpa only [Real.dist_eq] using hdist)
  have hb:0<∏i,boundaryFactor y₀ (L i):=zero_lt_one.trans_le (one_le_boundaryFactor_product y₀ L)
  have he:(∏i,boundaryFactor (densityY lam) (L i))-(∏i,boundaryFactor y₀ (L i))=
      (∏i,boundaryFactor y₀ (L i))*
        ((∏i,boundaryFactor (densityY lam) (L i))/(∏i,boundaryFactor y₀ (L i))-1):=by
    field_simp
  rw [Real.dist_eq,abs_sub_comm,he,abs_mul,abs_of_pos hb]
  calc
    _≤B*(eps/(2*B)):=mul_le_mul (hBound _ hy0 L hL) hh (abs_nonneg _) hBp.le
    _=eps/2:=by field_simp
    _<eps:=by linarith

/-- The exact physical n-scale coefficient approaches 1/(2π). -/
theorem area_cusp_coefficient_tendsto :
    Tendsto (fun lam:ℝ=>lam/(2*Real.pi*(2+lam))) atTop (𝓝 (1/(2*Real.pi))):=by
  have ht:Tendsto (fun lam:ℝ=>2/lam+1) atTop (𝓝 (1:ℝ)):=by
    have hi:Tendsto (fun lam:ℝ=>2/lam) atTop (𝓝 (0:ℝ)):=by
      simpa only [mul_zero,div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2:ℝ)
    simpa only [zero_add] using hi.add_const 1
  have hc:= (tendsto_const_nhds: Tendsto (fun _:ℝ=>1/(2*Real.pi)) atTop (𝓝 (1/(2*Real.pi)))).div ht
    (by norm_num)
  change Tendsto (fun lam:ℝ=>(1/(2*Real.pi))/(2/lam+1)) atTop (𝓝 ((1/(2*Real.pi))/1)) at hc
  simp only [div_one] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
  have hden:2/lam+1≠0:=ne_of_gt (by positivity)
  field_simp [hlam.ne',Real.pi_ne_zero,hden]

end WP.V5.Local.SphereFamily
