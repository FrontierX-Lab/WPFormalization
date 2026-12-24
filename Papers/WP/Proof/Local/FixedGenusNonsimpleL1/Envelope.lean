import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.RealMoment
import Papers.WP.Proof.Local.FixedGenusAHFirstMean.Signed
import Papers.WP.Proof.Local.FixedGenusAHSecondMean.Contribution
import Papers.WP.Proof.Local.FixedGenusCarrierOverlap.Overlap
import Papers.WP.Proof.Local.CuspLargeSecondMomentBound.Bound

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
namespace WP.V5.FixedNonsimpleL1
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.NonsimpleFirstMean WP.V5.AHS2CurrentJoin WP.V5.OrbitalS2
open WP.V5.Stage1.NonsimpleFunctional WP.V5.Stage1.OrbitalEndpoint
open WP.V5.DenseNonsimpleMean WP.V5.FixedAHMean WP.V5.FixedAHSecond WP.V5.FixedOverlap WP.V5.NonsimpleL2
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
  (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
  (Top:MulticurveTopology.{u,v,w,z} G H)
include hcA W0 Slices N Top

/-- True actual n^-2 second-moment envelope at EVERY fixed genus.
The cusp prefix, probability mass and square integrability are derived. -/
theorem original_fixed_genus_second_moment_envelope
 (g:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hfn:∀x,0≤f x):
 ∃(U:ℕ→ℝ)(L:ℝ),Tendsto U atTop (𝓝 L) ∧L≤(criticalNonsimpleFunctional M f T)^2 ∧
  ∀ᶠn in atTop,IsProbabilityMeasure (wpProbability G g n) ∧
   Integrable (fun X=>nonsimpleOrbital (A.model g n X) f T/(n:ℝ)) (wpProbability G g n) ∧
   Integrable (fun X=>(nonsimpleOrbital (A.model g n X) f T/(n:ℝ))^2) (wpProbability G g n) ∧
   (∫X,(nonsimpleOrbital (A.model g n X) f T/(n:ℝ))^2 ∂wpProbability G g n)≤U n:=by
 let K:=WP.V5.Stage1.JointTopology.eulerCap (4*T)+3
 let Q:Finset (ℕ×ℕ):=(Finset.range K).product (Finset.range K)
 let V(n:ℕ):ℝ:=∑q0∈Q,∑q1∈Q,∑z0:Fin K,∑z1:Fin K,
  genusCuspMeanContribution M q0 q1 z0.val z1.val f T g n
 obtain ⟨L,hVL,hL⟩:=actual_finite_fixed_genus_second_mean_with_upper M W0 Slices N Q K
  (by dsimp [K];omega) g f T B hf hfn
 obtain ⟨C,hC,hOverlap⟩:=actual_intersecting_pair_wp_fixed_genus_cusp A Top hcA W0 Slices T hf.1 g
 let U(n:ℕ):ℝ:=V n+C*B^2/(n:ℝ)
 have hInv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
 have hErr:Tendsto (fun n:ℕ=>C*B^2/(n:ℝ)) atTop (𝓝 0):=by
  simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x:=C*B^2)).mul hInv
 refine ⟨U,L,by simpa only [add_zero] using hVL.add hErr,hL,?_⟩
 have hFirst:=(original_nonsimple_fixed_genus_first_mean A hcA W0 Slices M N Top g f T B hf hfn).1
 filter_upwards [hOverlap,hFirst,eventually_ge_atTop (3:ℕ),
  eventually_ge_atTop (2*(WP.V5.Stage1.JointTopology.eulerCap (4*T)+2)+1)]
  with n hOm hi hn3 hCap
 have hst:Stable g n:=by unfold Stable;omega
 have hn1:1≤n:=by omega
 have hnp:0<(n:ℝ):=by exact_mod_cast (show 0 < n by omega)
 have hmass:G.wpMeasure g n (fun _=>0) univ≠0:=by
  have hv:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hst hn1
  have hm:G.wpMeasure g n (fun _=>0) univ=ENNReal.ofReal (cuspVolume G g n):=
   (ENNReal.ofReal_toReal (G.finite_volume _ _ _ hst (by simp))).symm
  rw [hm]
  exact (ENNReal.ofReal_pos.mpr hv).ne'
 have hProb:=wpProbability_isProbabilityMeasure G g n hst hmass
 have hiN:=hi.div_const (n:ℝ)
 have hv0:0≤V n:=Finset.sum_nonneg (fun q0 _=>Finset.sum_nonneg (fun q1 _=>
  Finset.sum_nonneg (fun z0 _=>Finset.sum_nonneg (fun z1 _=>
   WP.V5.CuspSecondBound.genus_mean_nonnegative_cusp M q0 q1 z0.val z1.val g n f T hfn))))
 have hOb:=hOm f f B B hf.2.1 hf.2.1 hf.2.2.2.2.1 hf.2.2.2.2.1
 have hOdiv:(∫⁻X,ENNReal.ofReal |WP.V5.NSSecond.intersectingPairSum
    (A.model g n X) f f T| ∂wpProbability G g n)/ENNReal.ofReal ((n:ℝ)^2)≤
   ENNReal.ofReal (C*B^2/(n:ℝ)):=by
  calc
   _≤ENNReal.ofReal (C*B*B*(n:ℝ))/ENNReal.ofReal ((n:ℝ)^2):=by gcongr
   _=_:=by
    rw [←ENNReal.ofReal_div_of_pos (sq_pos_of_pos hnp)]
    congr 1
    field_simp
 have hNN:(∫⁻X,ENNReal.ofReal ((nonsimpleOrbital (A.model g n X) f T/(n:ℝ))^2)
   ∂wpProbability G g n)≤ENNReal.ofReal (U n):=by
  rw [normalized_square_lintegral _ hnp]
  have hb:=WP.V5.CuspSecondBound.original_nonsimple_second_moment_upper_cusp M W0 Slices N Top
   (g:=g) (n:=n) hn3 T (by omega) f B hf hfn
  have he:=hb.trans (add_le_add le_rfl hOdiv)
  change _≤ENNReal.ofReal (V n)+ENNReal.ofReal (C*B^2/(n:ℝ)) at he
  exact he.trans_eq (ENNReal.ofReal_add hv0 (by positivity)).symm
 have hReal:=real_second_of_nn_bound hiN.aestronglyMeasurable
  (show 0≤U n by dsimp [U];positivity) hNN
 exact ⟨hProb,hiN,hReal⟩

end WP.V5.FixedNonsimpleL1
