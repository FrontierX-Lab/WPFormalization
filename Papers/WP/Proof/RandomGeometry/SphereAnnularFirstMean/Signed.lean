import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.ScalarLaw
import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.Regularity
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Signed

/-! True signed WP integrability and first moment on the actual sphere.
Positive parts are finite before the signed integral is subtracted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SphereMean
open WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.SimpleFirstMean WP.V5.AnnularMean
open WP.V5.Stage1.PositivePlanar.Weighted
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (T:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H T){n:ℕ}

include MI in
/-- ANY nonnegative Borel test whose physical-Jacobian pairing is integrable.
The integrability condition concerns the test, not a desired source mean. -/
theorem original_simple_nonnegative_mean (hn:WP.Stable 0 n)(W:ℝ)
    (q:ℝ→ℝ)(hq:Measurable q)(hq0:∀L,0 ≤ q L)
    (hI:IntegrableOn (fun L=>q L*sphereSimpleKernel G n L*L) (Icc (0:ℝ) W)):
    Integrable (fun X:G.Moduli 0 n (fun _=>0)=>simpleSum H X W q) (wpProbability G 0 n) ∧
    (∫X,simpleSum H X W q ∂wpProbability G 0 n)=
      (cuspVolume G 0 n)⁻¹*∫L in Icc (0:ℝ) W,q L*sphereSimpleKernel G n L*L:=by
  have hmNN:=(original_simple_nn_scalar_law T MI hn W (fun L=>ENNReal.ofReal (q L))
    (ENNReal.measurable_ofReal.comp hq)).1
  have hm:Measurable (fun X:G.Moduli 0 n (fun _=>0)=>simpleSum H X W q):=by
    have hh:=hmNN.ennreal_toReal
    have he:(fun X:G.Moduli 0 n (fun _=>0)=>(simpleSum H X W (fun L=>ENNReal.ofReal (q L))).toReal)=
        (fun X=>simpleSum H X W q):=by
      funext X
      rw [oldSimpleSum_ofReal (H:=H) X W q hq0,ENNReal.toReal_ofReal]
      exact Finset.sum_nonneg fun _ _=>hq0 _
    rwa [he] at hh
  have hp:∀X:G.Moduli 0 n (fun _=>0),0 ≤ simpleSum H X W q:=
    fun _=>Finset.sum_nonneg fun _ _=>hq0 _
  have hphi:∀ᵐL:ℝ∂volume.restrict (Icc (0:ℝ) W),0 ≤ q L*sphereSimpleKernel G n L*L:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
    exact mul_nonneg (mul_nonneg (hq0 L) (sphereSimpleKernel_nonneg G n L)) hL.1
  have heNN:=original_simple_nn_probability_scalar_law T MI hn W
    (fun L=>ENNReal.ofReal (q L)) (ENNReal.measurable_ofReal.comp hq)
  simp only [oldSimpleSum_ofReal (H:=H) _ W q hq0] at heNN
  have hpair:(∫⁻L in Icc (0:ℝ) W,ENNReal.ofReal (q L)*ENNReal.ofReal (sphereSimpleKernel G n L)*ENNReal.ofReal L)=
      ∫⁻L in Icc (0:ℝ) W,ENNReal.ofReal (q L*sphereSimpleKernel G n L*L):=by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro L _hL
    dsimp only
    rw [←ENNReal.ofReal_mul (hq0 L),←ENNReal.ofReal_mul (mul_nonneg (hq0 L) (sphereSimpleKernel_nonneg G n L))]
  rw [hpair] at heNN
  have hmass:(G.wpMeasure 0 n (fun _=>0) univ)≠0:=by
    have hv:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 n hn (by change 2<2*0+n at hn;omega)
    intro hz
    simp [cuspVolume,wpVolume,hz] at hv
  have hfinite:(∫⁻X:G.Moduli 0 n (fun _=>0),ENNReal.ofReal (simpleSum H X W q) ∂wpProbability G 0 n)≠⊤:=by
    rw [heNN]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hmass)
      ((lintegral_ofReal_ne_top_iff_integrable hI.aestronglyMeasurable hphi).mpr hI)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (Eventually.of_forall hp)).mp hfinite,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp) hm.aestronglyMeasurable,heNN,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  have hright:(∫⁻L in Icc (0:ℝ) W,ENNReal.ofReal (q L*sphereSimpleKernel G n L*L)).toReal=
      ∫L in Icc (0:ℝ) W,q L*sphereSimpleKernel G n L*L:=
    (integral_eq_lintegral_of_nonneg_ae hphi hI.aestronglyMeasurable).symm
  rw [hright]
  rfl

/-- Routine compact-test L1 is proved using the actual polynomial witness. -/
theorem bounded_sphere_pairing_integrable (n:ℕ)(W:ℝ)(q:ℝ→ℝ)(hq:Measurable q)
    (C:ℝ)(hC:∀L∈Icc (0:ℝ) W,|q L| ≤ C):
    IntegrableOn (fun L=>q L*sphereSimpleKernel G n L*L) (Icc (0:ℝ) W):=by
  have hc:Continuous (fun L:ℝ=>sphereKernelPolynomial P n L*L):=
    (sphereKernelPolynomial_continuous n).mul continuous_id
  have hi:=hc.continuousOn.integrableOn_Icc (μ:=volume) (a:=0) (b:=W)
  have hm:(fun L:ℝ=>q L*sphereSimpleKernel G n L*L)=ᵐ[volume.restrict (Icc (0:ℝ) W)]
      (fun L=>q L*(sphereKernelPolynomial P n L*L)):=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
    rw [sphereKernelPolynomial_eq_actual G n L hL.1]
    ring
  apply (Integrable.mono' (hi.norm.const_mul C) (hq.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_).congr hm.symm
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  change ‖q L*(sphereKernelPolynomial P n L*L)‖ ≤ C*‖sphereKernelPolynomial P n L*L‖
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC L hL) (norm_nonneg (sphereKernelPolynomial P n L*L))

include MI in
/-- ALL stable sphere types, ALL bounded Borel signed physical tests;
no large-genus adapter or extra moment premise is used. -/
theorem original_simple_signed_mean (hn:WP.Stable 0 n)(W:ℝ)
    (q:ℝ→ℝ)(hq:Measurable q)(C:ℝ)(hC:∀L∈Icc (0:ℝ) W,|q L| ≤ C):
    Integrable (fun X:G.Moduli 0 n (fun _=>0)=>simpleSum H X W q) (wpProbability G 0 n) ∧
    (∫X,simpleSum H X W q ∂wpProbability G 0 n)=
      (cuspVolume G 0 n)⁻¹*∫L in Icc (0:ℝ) W,q L*sphereSimpleKernel G n L*L:=by
  let qp:ℝ→ℝ:=fun L=>max (q L) 0
  let qn:ℝ→ℝ:=fun L=>max (-q L) 0
  have hqp:Measurable qp:=hq.max measurable_const
  have hqn:Measurable qn:=hq.neg.max measurable_const
  have hp0:∀L,0 ≤ qp L:=fun _=>le_max_right _ _
  have hn0:∀L,0 ≤ qn L:=fun _=>le_max_right _ _
  have hpb:∀L∈Icc (0:ℝ) W,|qp L| ≤ C:=by
    intro L hL;rw [abs_of_nonneg (hp0 L)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hC L hL)
  have hnb:∀L∈Icc (0:ℝ) W,|qn L| ≤ C:=by
    intro L hL;rw [abs_of_nonneg (hn0 L)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hC L hL)
  have hip:=bounded_sphere_pairing_integrable (G:=G) n W qp hqp C hpb
  have hin:=bounded_sphere_pairing_integrable (G:=G) n W qn hqn C hnb
  have hp:=original_simple_nonnegative_mean T MI hn W qp hqp hp0 hip
  have hm:=original_simple_nonnegative_mean T MI hn W qn hqn hn0 hin
  have he:(fun X:G.Moduli 0 n (fun _=>0)=>simpleSum H X W q)=
      (fun X=>simpleSum H X W qp-simpleSum H X W qn):=by
    funext X
    change (∑gamma∈shortSimpleFamily H X W,q (H.length gamma))=
      (∑gamma∈shortSimpleFamily H X W,qp (H.length gamma))-(∑gamma∈shortSimpleFamily H X W,qn (H.length gamma))
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _=>(positive_negative_identity _).symm
  refine ⟨he ▸ hp.1.sub hm.1,?_⟩
  rw [he,integral_sub hp.1 hm.1,hp.2,hm.2,←mul_sub,←integral_sub hip hin]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun L=>by
    dsimp only
    rw [←sub_mul,←sub_mul,show qp L-qn L=q L from positive_negative_identity _]

end WP.V5.Stage1.SphereMean
