import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.RealMoment
import Papers.WP.Proof.Local.NonsimpleFirstMean.Source
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Source

/-! A genuine actual second-moment upper envelope, obtained from the
source S2 comparison plus the literal original O(g) overlap. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.NonsimpleL2
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.NonsimpleFirstMean WP.V5.AHS2CurrentJoin WP.V5.OrbitalS2
open WP.V5.Stage1.NonsimpleFunctional
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
  (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
  (Top:MulticurveTopology.{u,v,w,z} G H)
include hcA W0 Slices N Top

/-- ONE actual numerical envelope with limiting value at most Omega_ns².
Square L1 and probability normalization are conclusions, proved from the
actual source moment bound. No second-moment assumption is supplied. -/
theorem original_second_moment_envelope
    (gs ns:ℕ→ℕ) (hg:Tendsto gs atTop atTop) (lam:ℝ) (hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) (hfn:∀x,0≤f x):
    ∃(U:ℕ→ℝ)(L:ℝ),Tendsto U atTop (𝓝 L) ∧L≤(nonsimpleFunctional M lam f T)^2 ∧
      ∀ᶠm in atTop,IsProbabilityMeasure (wpProbability G (gs m) (ns m)) ∧
        Integrable (fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(gs m:ℝ))
          (wpProbability G (gs m) (ns m)) ∧
        Integrable (fun X=>(nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(gs m:ℝ))^2)
          (wpProbability G (gs m) (ns m)) ∧
        (∫X,(nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(gs m:ℝ))^2
          ∂wpProbability G (gs m) (ns m))≤U m:=by
  let K:=WP.V5.Stage1.JointTopology.eulerCap (4*T)+3
  let Q:Finset (ℕ×ℕ):=(Finset.range K).product (Finset.range K)
  let V(g n:ℕ):ℝ:=∑q0∈Q,∑q1∈Q,∑z0:Fin K,∑z1:Fin K,
    genusMeanContribution M q0 q1 z0.val z1.val f T g n
  obtain ⟨L,hVL,hL⟩:=actual_finite_box_mean_with_upper M W0 Slices N Q K (by dsimp [K];omega)
    gs ns hg lam hlam hd f T B hf hfn
  obtain ⟨C,N0,hC,_hN,hOverlap⟩:=WP.V5.NSSecond.actual_intersecting_pair_wp_positive_compact
    A Top hcA W0 Slices T (lam/2) (lam+1) hf.1 (by linarith) (by linarith)
  let U(m:ℕ):ℝ:=V (gs m) (ns m)+C*B^2/(gs m:ℝ)
  have hGR:Tendsto (fun m=>(gs m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hg
  have hInv:Tendsto (fun m=>(gs m:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hGR
  have hErr:Tendsto (fun m=>C*B^2/(gs m:ℝ)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x:=C*B^2)).mul hInv
  refine ⟨U,L,?_,hL,?_⟩
  · simpa only [add_zero] using hVL.add hErr
  have hn:∀ᶠm in atTop,1≤ns m:=by
    filter_upwards [hd.eventually (eventually_gt_nhds hlam)] with m hm
    by_contra hh
    have hz:ns m=0:=by omega
    simp only [hz,Nat.cast_zero,zero_div,lt_self_iff_false] at hm
  have hRatio:∀ᶠm in atTop,(ns m:ℝ)/(gs m:ℝ)∈Icc (lam/2) (lam+1):=
    hd.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hLarge:∀ᶠm in atTop,2*T/Real.pi+2<(gs m:ℝ):=
    hGR.eventually (eventually_gt_atTop _)
  filter_upwards [hg.eventually_ge_atTop 3,hn,hRatio,hLarge,hg.eventually_ge_atTop N0,
    hg.eventually_ge_atTop (2*(WP.V5.Stage1.JointTopology.eulerCap (4*T)+2)+1)]
    with m hgm hnm hRat hLargeM hNm hCap
  have hst:Stable (gs m) (ns m):=by unfold Stable;omega
  have hgp:0<(gs m:ℝ):=by exact_mod_cast (show 0<gs m by omega)
  have hmass:G.wpMeasure (gs m) (ns m) (fun _=>0) univ≠0:=by
    have hv:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G (gs m) (ns m) hst hnm
    have hm:G.wpMeasure (gs m) (ns m) (fun _=>0) univ=ENNReal.ofReal (cuspVolume G (gs m) (ns m)):=
      (ENNReal.ofReal_toReal (G.finite_volume _ _ _ hst (by simp))).symm
    rw [hm]
    exact (ENNReal.ofReal_pos.mpr hv).ne'
  have hProb:=wpProbability_isProbabilityMeasure G (gs m) (ns m) hst hmass
  have hi:Integrable (fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(gs m:ℝ))
      (wpProbability G (gs m) (ns m)):=
    (original_nonsimple_probability_mean A hcA W0 Slices M N Top hgm hnm T hf.1 hLargeM f B hf hfn).1.div_const _
  have hv0:0≤V (gs m) (ns m):=Finset.sum_nonneg (fun q0 _=>Finset.sum_nonneg (fun q1 _=>
    Finset.sum_nonneg (fun z0 _=>Finset.sum_nonneg (fun z1 _=>
      genus_mean_nonnegative M q0 q1 z0.val z1.val _ _ f T hfn))))
  have hOb:=hOverlap (gs m) (ns m) hst hNm hRat f f B B hf.2.1 hf.2.1 hf.2.2.1 hf.2.2.1
    hf.2.2.2.2.1 hf.2.2.2.2.1
  have hOdiv:(∫⁻X,ENNReal.ofReal |WP.V5.NSSecond.intersectingPairSum
        (A.model (gs m) (ns m) X) f f T| ∂wpProbability G (gs m) (ns m))/
      ENNReal.ofReal ((gs m:ℝ)^2)≤ENNReal.ofReal (C*B^2/(gs m:ℝ)):=by
    calc
      _≤ENNReal.ofReal (C*B*B*(gs m:ℝ))/ENNReal.ofReal ((gs m:ℝ)^2):=by gcongr
      _=_:=by
        rw [←ENNReal.ofReal_div_of_pos (sq_pos_of_pos hgp)]
        congr 1
        field_simp [hgp.ne']
  have hNN:(∫⁻X,ENNReal.ofReal ((nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(gs m:ℝ))^2)
      ∂wpProbability G (gs m) (ns m))≤ENNReal.ofReal (U m):=by
    rw [normalized_square_lintegral _ hgp]
    have hb:=original_nonsimple_second_moment_upper M W0 Slices N Top hgm hnm T (by omega) f B hf hfn
    have he:=hb.trans (add_le_add le_rfl hOdiv)
    change _≤ENNReal.ofReal (V (gs m) (ns m))+ENNReal.ofReal (C*B^2/(gs m:ℝ)) at he
    exact he.trans_eq (ENNReal.ofReal_add hv0 (by positivity)).symm
  have hReal:=real_second_of_nn_bound hi.aestronglyMeasurable
    (show 0≤U m by dsimp only [U];exact add_nonneg hv0 (by positivity)) hNN
  exact ⟨hProb,hi,hReal⟩

end WP.V5.NonsimpleL2
