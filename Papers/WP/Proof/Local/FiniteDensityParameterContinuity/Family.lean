import Papers.WP.Proof.Local.FiniteDensityParameterContinuity.Mean
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Mean
import Papers.WP.Proof.Geometry.SimpleOrbitalFunctional.Continuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe v w z
open Set Filter MeasureTheory
open scoped BigOperators Classical Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.FiniteParameter
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.SourceSlotRealization WP.Critical WP.V5.RootRegularity WP.V5.CompleteMean
open WP.V5.Stage1.LeadingLimit WP.V5.NativeRootBudget WP.V5.OuterAssembly
open WP.V5.RootFunctional WP.V5.Stage1.PositivePlanar WP.V5.SourceUnbox
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.GlobalAllocation WP.V5.SourceLabels
open WP.V5.Stage1.AnnularBound WP.V5.AnnularMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}

/-- The actual annular length Jacobian with the original physical area
coefficient, once. This is the SAME finite-density annular component. -/
def actualAnnularJacobian (lam t:ℝ):ℝ:=
  t*((2*Real.pi*(2+lam))⁻¹*positivePlanarDensity P G lam t)

private lemma jacobian_continuousOn (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R):
    ContinuousOn (actualAnnularJacobian (G:=G) lam) (Icc (0:ℝ) R):=by
  have hh:=(WP.V5.Stage1.SmallWaist.limiting_jacobian_continuousOn P G lam hlam R hR).const_mul
    ((2*Real.pi*(2+lam))⁻¹)
  convert hh using 1
  funext t
  dsimp only [actualAnnularJacobian]
  ring

/-- Genuine L1 continuity of the actual area-scaled annular Jacobian on
all of the physical length interval, including its zero endpoint. -/
theorem actual_annular_jacobian_parameter_l1 (R:ℝ)(hR:0≤R)(lam0:ℝ)(h0:0<lam0):
    Tendsto (fun lam:ℝ=>∫t in Icc (0:ℝ) R,
      ‖actualAnnularJacobian (G:=G) lam t-actualAnnularJacobian (G:=G) lam0 t‖)
      (𝓝 lam0) (𝓝 (0:ℝ)):=by
  let J:ℝ→ℝ→ℝ:=actualAnnularJacobian (G:=G)
  let mu:Measure ℝ:=volume.restrict (Icc (0:ℝ) R)
  obtain ⟨M,hM,hMb⟩:=WP.V5.Stage1.SmallWaist.limiting_planar_density_compact_upper
    P G (lam0/2) (lam0+1) (by positivity) R
  let D:ℝ:=|(2*Real.pi*(2+lam0))⁻¹|+1
  let C:ℝ:=R*(D*M)
  have hc:ContinuousAt (fun lam:ℝ=>(2*Real.pi*(2+lam))⁻¹) lam0:=by
    apply (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).inv₀
    change 2*Real.pi*(2+lam0)≠0
    positivity
  have hbox:∀ᶠlam:ℝ in 𝓝 lam0,lam∈Icc (lam0/2) (lam0+1):=
    Icc_mem_nhds (by linarith) (by linarith)
  have hCoeff:∀ᶠlam:ℝ in 𝓝 lam0,|(2*Real.pi*(2+lam))⁻¹|≤D:=by
    filter_upwards [(tendsto_order.mp hc.tendsto.abs).2 D (by dsimp only [D];linarith)] with lam hlam
    exact hlam.le
  have hb (lam:ℝ)(hlam:lam∈Icc (lam0/2) (lam0+1))
      (hc':|(2*Real.pi*(2+lam))⁻¹|≤D)(t:ℝ)(ht:t∈Icc (0:ℝ) R):‖J lam t‖≤C:=by
    dsimp only [J,actualAnnularJacobian,C]
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_mul ht.2 (mul_le_mul hc' (hMb lam hlam t ht) (abs_nonneg _) (by dsimp only [D];positivity))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hR
  have h0b:lam0∈Icc (lam0/2) (lam0+1):=⟨by linarith,by linarith⟩
  have h0c:|(2*Real.pi*(2+lam0))⁻¹|≤D:=by dsimp only [D];linarith
  have ht:=tendsto_integral_filter_of_dominated_convergence (μ:=mu) (fun _t:ℝ=>2*C)
    (F:=(fun lam:ℝ=>fun t:ℝ=>‖J lam t-J lam0 t‖))
    (f:=(fun _t:ℝ=>0))
    (by
      filter_upwards [hbox] with lam hlam
      exact ((jacobian_continuousOn (G:=G) lam (by linarith [hlam.1]) R hR).sub
        (jacobian_continuousOn (G:=G) lam0 h0 R hR)).aestronglyMeasurable measurableSet_Icc |>.norm)
    (by
      filter_upwards [hbox,hCoeff] with lam hlam hcl
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb lam hlam hcl t ht,hb lam0 h0b h0c t ht]))
    continuousOn_const.integrableOn_Icc
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hd:ContinuousAt (fun lam:ℝ=>positivePlanarDensity P G lam t) lam0:=
        (WP.V5.Stage1.SimpleFunctional.density_continuousOn P G t ht.1).continuousAt (isOpen_Ioi.mem_nhds h0)
      have hj:ContinuousAt (fun lam:ℝ=>J lam t) lam0:=
        continuousAt_const.mul (hc.mul hd)
      have hz:Tendsto (fun lam:ℝ=>J lam t-J lam0 t) (𝓝 lam0) (𝓝 (0:ℝ)):=by
        simpa only [sub_self] using hj.tendsto.sub_const (J lam0 t)
      simpa only [norm_zero] using hz.norm)
  simpa only [integral_zero] using ht

private lemma weighted_integrable (J q:ℝ→ℝ)(R K:ℝ)(hK:0≤K)
    (hJ:ContinuousOn J (Icc (0:ℝ) R))(hq:Measurable q)
    (hb:∀t∈Icc (0:ℝ) R,|q t|≤K):
    IntegrableOn (fun t=>q t*J t) (Icc (0:ℝ) R):=by
  obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn hJ
  have hm:AEStronglyMeasurable (fun t=>q t*J t) (volume.restrict (Icc (0:ℝ) R)):=by
    simpa only [Pi.mul_def] using hq.aestronglyMeasurable.mul (hJ.aestronglyMeasurable measurableSet_Icc)
  apply Integrable.of_bound hm (K*max B 0)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul (hb t ht) ((hB t ht).trans (le_max_left _ _)) (norm_nonneg _) hK

/-- Annular parameter continuity is uniform BEFORE every bounded Borel
physical weight, by actual L1 continuity rather than a continuity field. -/
theorem actual_annular_integral_parameter_uniform (R:ℝ)(hR:0≤R)(lam0:ℝ)(h0:0<lam0)(K:ℝ)(hK:0≤K):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝 lam0,∀q:ℝ→ℝ,Measurable q→
      (∀t∈Icc (0:ℝ) R,|q t|≤K)→
      |(2*Real.pi*(2+lam))⁻¹*(∫t in Icc (0:ℝ) R,q t*t*positivePlanarDensity P G lam t)-
        (2*Real.pi*(2+lam0))⁻¹*(∫t in Icc (0:ℝ) R,q t*t*positivePlanarDensity P G lam0 t)|≤eps:=by
  let J:ℝ→ℝ→ℝ:=actualAnnularJacobian (G:=G)
  let mu:Measure ℝ:=volume.restrict (Icc (0:ℝ) R)
  intro eps heps
  have hd:0<eps/(K+1):=div_pos heps (by linarith)
  filter_upwards [Metric.tendsto_nhds.mp (actual_annular_jacobian_parameter_l1 (G:=G) R hR lam0 h0) _ hd,
    eventually_gt_nhds h0] with lam hlam hpos
  intro q hq hqK
  have hIN:=weighted_integrable (J lam) q R K hK (jacobian_continuousOn (G:=G) lam hpos R hR) hq hqK
  have hIC:=weighted_integrable (J lam0) q R K hK (jacobian_continuousOn (G:=G) lam0 h0 R hR) hq hqK
  have hIJ:Integrable (fun t=>‖J lam t-J lam0 t‖) mu:=
    ((jacobian_continuousOn (G:=G) lam hpos R hR).sub
      (jacobian_continuousOn (G:=G) lam0 h0 R hR)).norm.integrableOn_Icc
  have hb:∀ᵐt∂mu,‖q t*J lam t-q t*J lam0 t‖≤K*‖J lam t-J lam0 t‖:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [←mul_sub,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hqK t ht) (norm_nonneg _)
  have hInt:(∫t,q t*J lam t ∂mu)-(∫t,q t*J lam0 t ∂mu)=
      ∫t,q t*J lam t-q t*J lam0 t ∂mu:=by rw [integral_sub hIN hIC]
  have hN:‖(∫t,q t*J lam t ∂mu)-(∫t,q t*J lam0 t ∂mu)‖≤
      K*(∫t,‖J lam t-J lam0 t‖∂mu):=by
    rw [hInt,←integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae (hIN.sub hIC).norm (hIJ.const_mul K) hb)
  have heq (nu:ℝ):(2*Real.pi*(2+nu))⁻¹*(∫t in Icc (0:ℝ) R,q t*t*positivePlanarDensity P G nu t)=
      ∫t,q t*J nu t ∂mu:=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t=>by dsimp only [J,actualAnnularJacobian];ring)
  rw [heq lam,heq lam0]
  rw [Real.norm_eq_abs] at hN
  have hh:(∫t,‖J lam t-J lam0 t‖∂mu)≤eps/(K+1):=by
    have hnon:0≤∫t,‖J lam t-J lam0 t‖∂mu:=integral_nonneg (fun _=>norm_nonneg _)
    change dist (∫t,‖J lam t-J lam0 t‖∂mu) 0<eps/(K+1) at hlam
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hnon] using hlam.le
  calc
    _≤K*(∫t,‖J lam t-J lam0 t‖∂mu):=hN
    _≤K*(eps/(K+1)):=mul_le_mul_of_nonneg_left hh hK
    _≤eps:=by rw [←mul_div_assoc];exact (div_le_iff₀ (by linarith:0<K+1)).mpr (by nlinarith)

/-- The actual parabolic component varies continuously before ALL positive
orders and ALL unit Borel tests. -/
theorem actual_parabolic_parameter_uniform (R lam0:ℝ)(h0:0<lam0):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝 lam0,∀j:ℕ,0<j→
      ∀f:WindowTuple R j→ℝ,Measurable f→(∀t,|f t|≤1)→
      |lam/(2*Real.pi*(2+lam))*parabolicWindowFibre R j f-
        lam0/(2*Real.pi*(2+lam0))*parabolicWindowFibre R j f|≤eps:=by
  obtain ⟨K,hK,hbound⟩:=WP.V5.Local.ParabolicMean.uniform_positive_parabolic_bound R
  have hc:ContinuousAt (fun lam:ℝ=>lam/(2*Real.pi*(2+lam))) lam0:=by
    apply continuousAt_id.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
    change 2*Real.pi*(2+lam0)≠0
    positivity
  intro eps heps
  filter_upwards [Metric.tendsto_nhds.mp hc.tendsto (eps/K) (div_pos heps hK)] with lam hlam
  intro j hj f hf htest
  have hh:|lam/(2*Real.pi*(2+lam))-lam0/(2*Real.pi*(2+lam0))|≤eps/K:=by
    simpa only [Real.dist_eq] using hlam.le
  rw [←sub_mul,abs_mul]
  calc
    _≤(eps/K)*K:=mul_le_mul hh (hbound j hj f hf htest) (abs_nonneg _) (by positivity)
    _=eps:=div_mul_cancel₀ eps hK.ne'

variable {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))

include hF in
/-- The SAME actual three-part functional is locally uniformly continuous
at every finite positive density, before ALL original unit Borel tests. -/
theorem actual_family_parameter_uniform (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(lam0:ℝ)(h0:0<lam0):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝 lam0,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      |WP.V5.FiniteMean.totalLimitFunctional F lam R hR j hj f-
        WP.V5.FiniteMean.totalLimitFunctional F lam0 R hR j hj f|≤eps:=by
  obtain ⟨K,hK,hWeights⟩:=all_order_uniform_annular_weights R
  intro eps heps
  have he:0<eps/3:=by positivity
  filter_upwards [actual_nonannular_parameter_uniform W0 S F hF R hR j hj lam0 h0 (eps/3) he,
    actual_annular_integral_parameter_uniform (G:=G) R hR lam0 h0 K hK.le (eps/3) he,
    actual_parabolic_parameter_uniform R lam0 h0 (eps/3) he] with lam hn ha hp
  intro f hf
  have hw:=hWeights j hj f.val f.property.1 hf
  have hp':=hp j hj f.val f.property.1 hf
  have ha':=ha (annularWeight R j f.val) hw.1 (fun t _=>hw.2.2 t)
  have hn':=hn f hf
  let c:ℝ→ℝ:=fun nu=>nu/(2*Real.pi*(2+nu))
  let d:ℝ→ℝ:=fun nu=>1/(2*Real.pi*(2+nu))
  let p:ℝ:=parabolicWindowFibre R j f.val
  let a:ℝ→ℝ:=fun nu=>∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*positivePlanarDensity P G nu t
  let n:ℝ→ℝ:=fun nu=>fixedFullFormula F nu R hR j hj f
  change |(c lam*p+d lam*a lam+c lam*n lam)-(c lam0*p+d lam0*a lam0+c lam0*n lam0)|≤eps
  have heq:(c lam*p+d lam*a lam+c lam*n lam)-(c lam0*p+d lam0*a lam0+c lam0*n lam0)=
      ((c lam*p-c lam0*p)+(d lam*a lam-d lam0*a lam0))+(c lam*n lam-c lam0*n lam0):=by ring
  rw [heq]
  have h1:=abs_add_le (c lam*p-c lam0*p) (d lam*a lam-d lam0*a lam0)
  have h2:=abs_add_le ((c lam*p-c lam0*p)+(d lam*a lam-d lam0*a lam0)) (c lam*n lam-c lam0*n lam0)
  change |c lam*p-c lam0*p|≤eps/3 at hp'
  change |c lam*n lam-c lam0*n lam0|≤eps/3 at hn'
  have ha'':|d lam*a lam-d lam0*a lam0|≤eps/3:=by simpa only [d,a,one_div] using ha'
  linarith


include W0 S in
/-- ONE actual scalar family, before all density parameters and tests,
has the actual positive-finite-density WP mean, local uniform continuity
at every finite positive density, and both proved parameter endpoints.
This does not identify a limiting surface law or a genus-zero prelimit. -/
theorem exists_actual_mean_with_continuity_and_endpoints:
    ∃L:(∀(_lam R:ℝ)(_hR:0≤R)(j:ℕ)(_hj:0<j),BorelWindowTest R j→ℝ),
      ∃LI:(∀(R:ℝ)(_hR:0≤R)(j:ℕ)(_hj:0<j),BorelWindowTest R j→ℝ),
      (∀(T:MulticurveTopology.{0,v,w,z} G H)(_MI:MirzakhaniIntegration G H T)
        (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m)),Tendsto gs atTop atTop→
        ∀lam:ℝ,0<lam→Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)→
        ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,
        ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
          |prelimitWindowIntegral SB (gs m) (ns m) (hs m) R j f.val-L lam R hR j hj f|≤eps) ∧
      (∀(lam0:ℝ),0<lam0→∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),
        ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝 lam0,
        ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
          |L lam R hR j hj f-L lam0 R hR j hj f|≤eps) ∧
      (∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝[>] (0:ℝ),
        ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→|L lam R hR j hj f|<eps) ∧
      ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∀ᶠlam:ℝ in atTop,
        ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→|L lam R hR j hj f-LI R hR j hj f|≤eps := by
  obtain ⟨F0,hRep,hMean⟩:=WP.V5.FiniteMean.exists_actual_source_mean_finite_density_model SB W0 S
  exact ⟨fun lam R hR j hj f=>WP.V5.FiniteMean.totalLimitFunctional F0 lam R hR j hj f,
    fun R hR j hj f=>WP.V5.Local.SphereFamily.criticalTotalFunctional F0 R hR j hj f,hMean,
    fun lam0 h0 R hR j hj=>actual_family_parameter_uniform W0 S F0 hRep R hR j hj lam0 h0,
    fun R hR j hj=>WP.V5.Local.PlaneEndpoint.actual_limit_family_plane_endpoint W0 S F0 hRep R hR j hj,
    fun R hR j hj=>WP.V5.Local.SphereFamily.actual_family_infinity_uniform W0 S F0 hRep R hR j hj⟩

end WP.V5.Local.FiniteParameter
