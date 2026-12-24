import Papers.WP.Proof.Local.ActualFiniteDensityMean.SourceBound
import Papers.WP.Proof.Coefficients.V5LeadingFixedDensity.Parameters
import Papers.WP.Proof.Local.ParabolicMean.Arithmetic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Classical Topology
namespace WP.V5.FiniteMean

/-- Standard uniform norm transfer, used only after the actual source
component limits and their norm bounds have been proved. -/
theorem uniform_scalar_rescale {T:Type*}(Q:T→Prop)(f:ℕ→T→ℝ)(L:T→ℝ)
 (hf:∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀t:T,Q t→|f m t-L t|≤eps)
 (C:ℝ)(hC:0≤C)(hb:∀t:T,Q t→|L t|≤C)(cs:ℕ→ℝ)(c:ℝ)(hc:Tendsto cs atTop (𝓝 c)):
 ∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀t:T,Q t→|cs m*f m t-c*L t|≤eps:=by
 intro eps heps
 let D:ℝ:=abs c+C+2
 have hD:0<D:=by dsimp [D];positivity
 let delta:=eps/D
 have hd:0<delta:=div_pos heps hD
 obtain ⟨Nf,hNf⟩:=hf delta hd
 have hCoeff:∀ᶠm in atTop,abs (cs m-c)≤delta:=by
  filter_upwards [(Metric.tendsto_nhds.mp hc) delta hd] with m hm
  exact (show abs (cs m-c)<delta by simpa only [Real.dist_eq] using hm).le
 have hCBound:∀ᶠm in atTop,abs (cs m)≤abs c+1:=by
  filter_upwards [(tendsto_order.mp hc.abs).2 (abs c+1) (by linarith)] with m hm
  exact hm.le
 obtain ⟨Nc,hNc⟩:=eventually_atTop.mp (hCoeff.and hCBound)
 refine ⟨max Nf Nc,?_⟩
 intro m hm t ht
 have hfn:=hNf m ((le_max_left Nf Nc).trans hm) t ht
 obtain ⟨hcn,hcb⟩:=hNc m ((le_max_right Nf Nc).trans hm)
 calc
  abs (cs m*f m t-c*L t)=abs (cs m*(f m t-L t)+(cs m-c)*L t):=by congr 1;ring
  _≤abs (cs m)*abs (f m t-L t)+abs (cs m-c)*abs (L t):=by simpa only [abs_mul] using abs_add_le (cs m*(f m t-L t)) ((cs m-c)*L t)
  _≤(abs c+1)*delta+delta*C:=add_le_add
    (mul_le_mul hcb hfn (abs_nonneg _) (by positivity))
    (mul_le_mul hcn (hb t ht) (abs_nonneg _) hd.le)
  _≤D*delta:=by dsimp [D];nlinarith
  _=eps:=by dsimp [delta];exact mul_div_cancel₀ eps hD.ne'

open WP.External WP.V5.Local.ParabolicMean WP.V5.Stage1.LeadingLimit
/-- Physical genus/area scaling; no endpoint source-kernel claim is made. -/
theorem genus_area_scale_tendsto (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))
 (hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)):
 Tendsto (fun m=>(gs m:ℝ)/physicalArea (gs m) (ns m)) atTop
  (𝓝 (1/(2*Real.pi*(2+lam)))):=by
 have h:=(coefficient_tendsto_finite_density gs ns hs lam hlam.le hg hd).div hd hlam.ne'
 have hn:=cusps_tendsto_of_positive_density gs ns hg lam hlam hd
 have hLimit:lam/(2*Real.pi*(2+lam))/lam=1/(2*Real.pi*(2+lam)):=by field_simp
 rw [hLimit] at h
 apply h.congr'
 filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 1] with m hgm hnm
 have hg0:(gs m:ℝ)≠0:=by exact_mod_cast (show gs m≠0 by omega)
 have hn0:(ns m:ℝ)≠0:=by exact_mod_cast (show ns m≠0 by omega)
 change ((ns m:ℝ)/physicalArea (gs m) (ns m))/((ns m:ℝ)/(gs m:ℝ))=
  (gs m:ℝ)/physicalArea (gs m) (ns m)
 field_simp [hg0,hn0]

end WP.V5.FiniteMean
