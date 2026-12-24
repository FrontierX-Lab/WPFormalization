import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Normal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.OrbitalS2
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedGenus WP.V5.CompleteMean
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)
variable {k1 k2:ℕ}(p:SlotPattern (k1+k2))
local notation "S2"=>twoRootSkeleton p (Equiv.refl _)

private theorem s2_kernel_uniform (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))(W:ℝ)(hW:0≤W):
 TendstoUniformlyOn (fun m=>fun y:PositiveLengths (Fintype.card p.Edge)=>
  (jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1)
   (gs m) (ns m) y.val/cuspVolume G (gs m) (ns m))/(ns m:ℝ)^2)
  (fun y=>fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val)
  atTop (physicalBox (Fintype.card p.Edge) W):=by
 have ht:=actual_complete_kernel_fixed_density_uniform P G (S2) hp (roots p)
  (Or.inr (roots_card p)) (rootProfile p g0 g1) (rootProfile p a0 a1)
  (root_profile_stable p g0 g1 a0 a1 st0 st1) (edge_cover p) gs ns hg lam hlam hd W hW
 have hsub:physicalBox (Fintype.card p.Edge) W⊆
  (Subtype.val:PositiveLengths (Fintype.card p.Edge)→(Fin (Fintype.card p.Edge)→ℝ))⁻¹'
   {x|∀e,x e∈Icc (0:ℝ) W}:=fun y hy e=>⟨(y.property e).le,hy e⟩
 simpa only [Function.comp_def,roots_card] using (ht.comp Subtype.val).mono hsub

private theorem s2_kernel_bound (g0 g1 a0 a1 g n:ℕ)(W:ℝ):
 ∃C:ℝ,0≤C ∧∀y∈physicalBox (Fintype.card p.Edge) W,
 |(jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) g n y.val/
   cuspVolume G g n)/(n:ℝ)^2|≤C:=by
 obtain ⟨C,hC,hB⟩:=bounded_jointKernel_on_box (G:=G) (S2) (roots p)
  (rootProfile p g0 g1) (rootProfile p a0 a1) g n W
 refine ⟨C/|(n:ℝ)|,by positivity,?_⟩
 intro y hy
 rw [pow_two,div_mul_eq_div_div,abs_div]
 exact div_le_div_of_nonneg_right (hB y hy) (abs_nonneg _)

private theorem s2_model_measurable (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)):
 Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>
  fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val):=by
 apply measurable_of_tendsto_metrizable
  (fun m=>(measurable_jointKernel (S2) (roots p) (rootProfile p g0 g1)
    (rootProfile p a0 a1) (gs m) (ns m)).div_const _ |>.div_const _)
 apply tendsto_pi_nhds.mpr
 intro y
 let W:=∑e,y.val e
 have hW:0≤W:=Finset.sum_nonneg (fun e _=>(y.property e).le)
 have hy:y∈physicalBox (Fintype.card p.Edge) W:=fun e=>
  Finset.single_le_sum (fun j _=>(y.property j).le) (Finset.mem_univ e)
 exact (s2_kernel_uniform p hp g0 g1 a0 a1 st0 st1 gs ns hg lam hlam hd W hW).tendsto_at hy

private theorem s2_model_bound (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))(W:ℝ)(hW:0≤W):
 ∃C:ℝ,0≤C ∧∀y∈physicalBox (Fintype.card p.Edge) W,
 |fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val|≤C:=by
 have hu:=s2_kernel_uniform (G:=G) p hp g0 g1 a0 a1 st0 st1 gs ns hg lam hlam hd W hW
 have he:=((Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num))
 obtain ⟨m,hm⟩:=eventually_atTop.mp he
 obtain ⟨C,hC,hB⟩:=s2_kernel_bound (G:=G) p g0 g1 a0 a1 (gs m) (ns m) W
 refine ⟨C+1,by linarith,?_⟩
 intro y hy
 have herr:|fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val-
  (jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) (gs m) (ns m) y.val/
   cuspVolume G (gs m) (ns m))/(ns m:ℝ)^2|≤1:=by
  simpa only [Real.dist_eq] using (hm m le_rfl y hy).le
 calc
  _=|(fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val-
    (jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) (gs m) (ns m) y.val/
     cuspVolume G (gs m) (ns m))/(ns m:ℝ)^2)+
    (jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) (gs m) (ns m) y.val/
     cuspVolume G (gs m) (ns m))/(ns m:ℝ)^2|:=by congr 1;ring
  _≤1+C:=(abs_add_le _ _).trans (add_le_add herr (hB y hy))
  _=C+1:=by ring

def actualDensity (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))
 (f:ℝ→ℝ)(T:ℝ)(g n:ℕ)(y:PositiveLengths (Fintype.card p.Edge)):ℝ:=
 actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
 (jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) g n y.val/cuspVolume G g n)

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Genuine uniform test error and absolute L1 for SAME actual AH roots,
ALL exterior genus/cusp allocations, and the literal source edge measure. -/
theorem actual_normalized_mean_uniform (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))(T B W:ℝ)(hW:0≤W):
 let mu:=positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)
 let L:=fun f:ℝ→ℝ=>fun y:PositiveLengths (Fintype.card p.Edge)=>
  actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val
 (∀f,HuangTest f T B→Integrable (L f) mu) ∧
 (∀m f,HuangTest f T B→Integrable (fun y=>actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m) y/(ns m:ℝ)^2) mu) ∧
 ∀eps:ℝ,0<eps→∃m0:ℕ,∀m≥m0,∀f,HuangTest f T B→
 |(∫y,actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m) y ∂mu)/(ns m:ℝ)^2-∫y,L f y ∂mu|≤eps:=by
 dsimp only
 let mu:=positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)
 let Kn:=fun (m:ℕ)(y:PositiveLengths (Fintype.card p.Edge))=>
  (jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1)
   (gs m) (ns m) y.val/cuspVolume G (gs m) (ns m))/(ns m:ℝ)^2
 let K:=fun y:PositiveLengths (Fintype.card p.Edge)=>
  fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val
 have hKn:∀m,Measurable (Kn m):=fun m=>(measurable_jointKernel (S2) (roots p)
  (rootProfile p g0 g1) (rootProfile p a0 a1) (gs m) (ns m)).div_const _ |>.div_const _
 have hK:Measurable K:=s2_model_measurable p hp g0 g1 a0 a1 st0 st1 gs ns hg lam hlam hd
 have hLim:=s2_kernel_uniform (G:=G) p hp g0 g1 a0 a1 st0 st1 gs ns hg lam hlam hd W hW
 obtain ⟨C,hC,hb⟩:=actual_weighted_integral_bound M p W0 Slices N g0 g1 a0 a1 st0 st1 hk0 hk1 T B W hW
 obtain ⟨CK,hCK,hBK⟩:=s2_model_bound (G:=G) p hp g0 g1 a0 a1 st0 st1 gs ns hg lam hlam hd W hW
 have hiK(f:ℝ→ℝ)(hf:HuangTest f T B):=(hb f hf CK K hCK hK hBK).1
 have hiN(m:ℕ)(f:ℝ→ℝ)(hf:HuangTest f T B):
  Integrable (fun y=>actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Kn m y) mu:=by
  obtain ⟨D,hD,hBD⟩:=s2_kernel_bound (G:=G) p g0 g1 a0 a1 (gs m) (ns m) W
  exact (hb f hf D (Kn m) hD (hKn m) hBD).1
 refine ⟨hiK,?_,?_⟩
 · intro m f hf
   simpa only [actualDensity,Kn,mul_div_assoc] using hiN m f hf
 · intro eps heps
   let delta:=eps/(C+1)
   have hdelta:0<delta:=div_pos heps (by linarith)
   have hev:∀ᶠm in atTop,∀y∈physicalBox (Fintype.card p.Edge) W,|Kn m y-K y|<delta:=by
    simpa only [Real.dist_eq,abs_sub_comm] using (Metric.tendstoUniformlyOn_iff.mp hLim) delta hdelta
   obtain ⟨m0,hm0⟩:=eventually_atTop.mp hev
   refine ⟨m0,?_⟩
   intro m hm f hf
   have hh:=hb f hf delta (fun y=>Kn m y-K y) hdelta.le
    ((hKn m).sub hK) (fun y hy=>(hm0 m hm y hy).le)
   dsimp only at hh
   have he:(fun y:PositiveLengths (Fintype.card p.Edge)=>
    actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*(Kn m y-K y))=
    (fun y=>actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Kn m y-
     actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*K y):=by funext y;ring
   rw [he,integral_sub (hiN m f hf) (hiK f hf)] at hh
   have hEq:(∫y,actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m) y ∂mu)/(ns m:ℝ)^2=
    ∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Kn m y ∂mu:=by
     rw [←integral_div]
     apply integral_congr_ae
     exact Eventually.of_forall (fun y=>by dsimp [actualDensity,Kn];ring)
   rw [hEq]
   exact hh.2.trans (by
    calc
     C*delta=C*eps/(C+1):=by dsimp [delta];ring
     _≤eps:=(div_le_iff₀ (by linarith:0<C+1)).mpr (by nlinarith))

include W0 Slices N in
/-- Actual g^-2 full-kernel mean, with true lambda² and no area divisor.
The n>0 condition needed for rescaling is proved eventually from density. -/
theorem actual_second_mean_tendsto (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B W:ℝ)(hf:HuangTest f T B)(hW:0≤W):
 Tendsto (fun m=>(∫y,actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m) y
  ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W))/(gs m:ℝ)^2) atTop
 (𝓝 (lam^2*∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
  fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val
  ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W))) :=by
 have he:=actual_normalized_mean_uniform M p W0 Slices N hp g0 g1 a0 a1 st0 st1 hk0 hk1 gs ns hg lam hlam hd T B W hW
 have hn:Tendsto (fun m=>(∫y,actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m) y
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W))/(ns m:ℝ)^2) atTop
  (𝓝 (∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W))):=by
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨m0,hm0⟩:=he.2.2 (eps/2) (by positivity)
  exact ⟨m0,fun m hm=>by simpa only [Real.dist_eq] using lt_of_le_of_lt (hm0 m hm f hf) (by linarith)⟩
 apply ((hd.pow 2).mul hn).congr'
 filter_upwards [hd.eventually (eventually_ne_nhds hlam.ne')] with m hm
 have hne:(ns m:ℝ)≠0:=fun hz=>hm (by rw [hz,zero_div])
 field_simp

include W0 Slices N in
/-- The undivided actual density is L1 eventually, before ALL tests. This
uses genuine n>0 and never treats a Bochner default as an L1 proof. -/
theorem eventually_actual_density_integrable (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))(T B W:ℝ)(hW:0≤W):
 ∀ᶠm in atTop,∀f:ℝ→ℝ,HuangTest f T B→
 Integrable (actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m))
  (positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)):=by
 have he:=actual_normalized_mean_uniform M p W0 Slices N hp g0 g1 a0 a1 st0 st1 hk0 hk1 gs ns hg lam hlam hd T B W hW
 filter_upwards [hd.eventually (eventually_ne_nhds hlam.ne')] with m hm
 intro f hf
 have hn:(ns m:ℝ)≠0:=fun hz=>hm (by rw [hz,zero_div])
 have hi:=(he.2.1 m f hf).const_mul ((ns m:ℝ)^2)
 convert hi using 1
 funext y
 field_simp

/-- Nonnegativity is inherited from the complete actual same-G kernels,
not asserted from a formal expression for the limit. -/
theorem actual_fixed_model_nonneg (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (y:PositiveLengths (Fintype.card p.Edge)):
 0≤fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val:=by
 let W:=∑e,y.val e
 have hW:0≤W:=Finset.sum_nonneg (fun e _=>(y.property e).le)
 have hy:y∈physicalBox (Fintype.card p.Edge) W:=fun e=>
  Finset.single_le_sum (fun j _=>(y.property j).le) (Finset.mem_univ e)
 apply ge_of_tendsto (s2_kernel_uniform (G:=G) p hp g0 g1 a0 a1 st0 st1 gs ns hg lam hlam hd W hW |>.tendsto_at hy)
 apply Eventually.of_forall
 intro m
 apply div_nonneg _ (sq_nonneg _)
 apply div_nonneg _ ENNReal.toReal_nonneg
 unfold jointKernel rootCuspKernel
 apply Finset.sum_nonneg
 intro gen _
 apply Finset.sum_nonneg
 intro sigma _
 split_ifs
 · unfold MulticurveCutData.volumeProduct
   exact Finset.prod_nonneg (fun c _=>ENNReal.toReal_nonneg)
 · exact le_refl 0

/-- Every positive selected genus kills the full original leading model. -/
theorem actual_nonplanar_model_zero (g0 g1 a0 a1:ℕ)(hn:g0≠0∨g1≠0)
 (lam:ℝ)(y:PositiveLengths (Fintype.card p.Edge)):
 fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val=0:=by
 have hne:selectedRoots p 0≠selectedRoots p 1:=by
  intro he;exact (by decide:(0:Fin 2)≠1) ((selectedRoots_injective p) he)
 have he:(∑i∈roots p,rootProfile p g0 g1 i)=g0+g1:=by
  rw [roots,Finset.sum_pair hne,rootProfile_first,rootProfile_second]
 unfold fixedModel
 apply Finset.sum_eq_zero
 intro v hv
 have hzero:=((Finset.mem_filter.mp hv).2.2).1
 rw [he] at hzero
 exact False.elim (by rcases hn with h0|h1 <;> omega)

end WP.V5.OrbitalS2
