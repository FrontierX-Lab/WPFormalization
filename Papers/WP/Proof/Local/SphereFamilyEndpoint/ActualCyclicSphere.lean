import Papers.WP.Proof.Local.AnnularSecondMoment.Catalogue
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Mean
import Papers.WP.Proof.Local.SphereCapBoxLimit.Profile
import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.Signed
import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.DensityLimit

/-! The actual annular part of the finite WP sphere limit in W.7. The
unoriented two-cap symmetry is the physical sphere kernel, and the final
factor is the sphere's own frame area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe v w z
open Set MeasureTheory Filter
open scoped Topology Classical

namespace WP.V5.Local.SphereFamily
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.AnnularVariance WP.V5.AnnularMean WP.V5.Stage1.AnnularBound
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.PositiveTupleSplit WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.SphereMean WP.V5.RawFibre WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (MI : MirzakhaniIntegration G H T)

private def areaScaledSphereDensity (n : ℕ) (L : ℝ) : ℝ :=
  ((n:ℝ)/(2*Real.pi*((n:ℝ)-2)))*sphereSimpleDensity G n L

private theorem areaScaledSphereDensity_tendsto (R : ℝ) (hR : 0 ≤ R)
    (L : ℝ) (hL : L ∈ Icc 0 R) :
    Tendsto (fun n : ℕ => areaScaledSphereDensity (G := G) n L) atTop
      (𝓝 (criticalAnnularDensity (G := G) L)) := by
  have h := WP.V5.Stage1.SphereLimit.ambient_sphere_scale_tendsto.mul (sphereSimpleDensity_tendsto G R hR L hL)
  have hDensity : (1/(2*Real.pi))*criticalSimpleDensity G L = criticalAnnularDensity (G := G) L := by
    unfold criticalAnnularDensity criticalSimpleDensity
    ring
  rw [hDensity] at h
  exact h

private theorem areaScaledSphereDensity_continuousOn (n : ℕ) (R : ℝ) :
    ContinuousOn (areaScaledSphereDensity (G := G) n) (Icc 0 R) :=
  continuousOn_const.mul (sphereSimpleDensity_continuousOn G n R)

private theorem actual_sphere_annular_density_error (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => ∫ L in Icc 0 R,
      |areaScaledSphereDensity (G := G) n L-criticalAnnularDensity (G := G) L| *L) atTop (𝓝 0) := by
  let μ := volume.restrict (Icc (0:ℝ) R)
  have hμ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨D,hD,N,hB⟩ := sphereSimpleDensity_uniform_box_bound G R hR
  let C := (|(1:ℝ)/(2*Real.pi)|+1)*D
  have hscale : ∀ᶠ n : ℕ in atTop, |(n:ℝ)/(2*Real.pi*((n:ℝ)-2))| ≤ |(1:ℝ)/(2*Real.pi)|+1 := by
    exact (WP.V5.Stage1.SphereLimit.ambient_sphere_scale_tendsto.abs.eventually_lt_const
      (lt_add_one _)).mono (fun n h => le_of_lt h)
  have hb : ∀ᶠ n : ℕ in atTop, ∀ L ∈ Icc 0 R, |areaScaledSphereDensity (G := G) n L| ≤ C := by
    filter_upwards [hscale,eventually_ge_atTop N] with n hn hN
    intro L hL
    unfold areaScaledSphereDensity
    rw [abs_mul]
    exact mul_le_mul hn (hB n hN L hL) (abs_nonneg _) (by positivity)
  have hCritB (L : ℝ) (hL : L ∈ Icc 0 R) : |criticalAnnularDensity (G := G) L| ≤ C :=
    le_of_tendsto (areaScaledSphereDensity_tendsto (G := G) R hR L hL).abs (hb.mono fun n h => h L hL)
  have hCritM : AEStronglyMeasurable (criticalAnnularDensity (G := G)) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (areaScaledSphereDensity_continuousOn (G := G) n R).aestronglyMeasurable measurableSet_Icc)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
    exact areaScaledSphereDensity_tendsto (G := G) R hR L hL
  have he : Tendsto (fun n : ℕ => ∫ L, |areaScaledSphereDensity (G := G) n L-
      criticalAnnularDensity (G := G) L| *L ∂μ) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => 2*C*R)
    · exact Eventually.of_forall (fun n =>
        (((areaScaledSphereDensity_continuousOn (G := G) n R).aestronglyMeasurable measurableSet_Icc).sub
          hCritM).norm.mul measurable_id.aestronglyMeasurable)
    · filter_upwards [hb] with n hbn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
      rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg hL.1]
      exact (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hbn L hL,hCritB L hL])) hL.1).trans
        (mul_le_mul_of_nonneg_left hL.2 (by dsimp [C];positivity))
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
      simpa only [sub_self,abs_zero,zero_mul] using
        ((areaScaledSphereDensity_tendsto (G := G) R hR L hL).sub_const
          (criticalAnnularDensity (G := G) L)).abs.mul_const L
  simpa only [integral_zero] using he

include MI AC in
/-- The signed actual unoriented cyclic-cover expectation on a WP sphere,
with exactly its own area and normalized genus-zero WP kernel. -/
private theorem physical_sphere_annular_expectation (n : ℕ) (hn : 3 ≤ n)
    (R : ℝ) (j : ℕ) (hj : 0 < j) (f : WindowTuple R j → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    (∫ X : G.Moduli 0 n (fun _ => 0),
      ∑' gamma : SimpleCurve (A.model 0 n X),
        hyperbolicSignedFibre ((A.model 0 n X).curves.length gamma.val)
          ((A.model 0 n X).curves.representative gamma.val).period_pos R j (extendWindowTest f)
      ∂wpProbability G 0 n)/(2*Real.pi*((n:ℝ)-2)) =
    ∫ L in Icc 0 R, annularWeight R j f L*L*areaScaledSphereDensity (G := G) n L := by
  have hs : WP.Stable 0 n := by unfold WP.Stable; omega
  obtain ⟨K,_,hK,hBound⟩ := actual_annular_weight_bounded R j hj f hf C hC
  have he := (original_simple_signed_mean T MI hs R _ hK K (fun L _ => hBound L)).2
  simp_rw [source_annular_sum_eq_old A T AC _ R j hj f]
  rw [he]
  let c := (2*Real.pi*((n:ℝ)-2))⁻¹*(cuspVolume G 0 n)⁻¹
  calc
    _ = c*(∫ L in Icc 0 R,annularWeight R j f L*sphereSimpleKernel G n L*L) := by
      dsimp [c]
      ring
    _ = ∫ L in Icc 0 R,c*(annularWeight R j f L*sphereSimpleKernel G n L*L) :=
      (integral_const_mul _ _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with L
      have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      unfold areaScaledSphereDensity sphereSimpleDensity
      dsimp [c]
      field_simp [hn0]

include MI AC in
/-- Finite-sphere arm of W.7, annular contribution, with one error before
all original unit Borel tests and all positive factorial orders. The source
measure is the actual complete genus-zero family with n cusps. The original
n+1 indexing is obtained by replacing n by n+1 in the eventual statement. -/
theorem actual_sphere_annular_uniform_w7 (R : ℝ) (hR : 0 ≤ R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ (j : ℕ), 0 < j → ∀ f : BorelWindowTest R j, (∀ a, |f.val a| ≤ 1) →
      |(∫ X : G.Moduli 0 n (fun _ => 0),
        ∑' gamma : SimpleCurve (A.model 0 n X),
          hyperbolicSignedFibre ((A.model 0 n X).curves.length gamma.val)
            ((A.model 0 n X).curves.representative gamma.val).period_pos R j (extendWindowTest f.val)
        ∂wpProbability G 0 n)/(2*Real.pi*((n:ℝ)-2))-
        ∫ L in Icc 0 R, annularWeight R j f.val L*L*criticalAnnularDensity (G := G) L| ≤ ε := by
  obtain ⟨K,hK,hweights⟩ := all_order_uniform_annular_weights R
  let μ := volume.restrict (Icc (0:ℝ) R)
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have ht := (actual_sphere_annular_density_error (G := G) R hR).const_mul K
  simp only [mul_zero] at ht
  intro ε hε
  filter_upwards [eventually_ge_atTop (3 : ℕ), Metric.tendsto_nhds.mp ht ε hε] with n hn hεn
  intro j hj f hf
  obtain ⟨hm,_hp,hBound⟩ := hweights j hj f.val f.property.1 hf
  let q := annularWeight R j f.val
  let D := fun L => areaScaledSphereDensity (G := G) n L-criticalAnnularDensity (G := G) L
  have hC : ContinuousOn (fun L : ℝ => L*areaScaledSphereDensity (G := G) n L) (Icc 0 R) :=
    continuous_id.continuousOn.mul (areaScaledSphereDensity_continuousOn (G := G) n R)
  have hD : ContinuousOn (fun L : ℝ => L*D L) (Icc 0 R) := by
    have hd := hC.sub (critical_annular_jacobian_continuous (G := G) R hR)
    convert hd using 1
    funext L
    dsimp [D]
    ring
  obtain ⟨C,hCnorm⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
  have ha : Integrable (fun L => q L*L*areaScaledSphereDensity (G := G) n L) μ := by
    have hi : Integrable (fun L => q L*(L*areaScaledSphereDensity (G := G) n L)) μ := by
      apply Integrable.of_bound (hm.aestronglyMeasurable.mul (hC.aestronglyMeasurable measurableSet_Icc)) (K*C)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
      change ‖q L*(L*areaScaledSphereDensity (G := G) n L)‖ ≤ K*C
      rw [norm_mul,Real.norm_eq_abs (q L)]
      exact mul_le_mul (hBound L) (hCnorm L hL) (norm_nonneg _) hK.le
    simpa only [mul_assoc] using hi
  have hcrit := critical_annular_integrable (G := G) R hR K hK.le q hm (fun L _ => hBound L)
  have hi : Integrable (fun L => q L*L*D L) μ := by
    apply (ha.sub hcrit).congr
    filter_upwards with L
    change q L*L*areaScaledSphereDensity (G := G) n L-q L*L*criticalAnnularDensity (G := G) L = q L*L*D L
    dsimp only [D]
    rw [mul_sub]
  have hnorm (L : ℝ) (hL : L ∈ Icc 0 R) : ‖L*D L‖ = |D L| *L := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hL.1,mul_comm]
  have hLoss : Integrable (fun L => |D L| *L) μ := by
    apply hD.integrableOn_compact isCompact_Icc |>.norm.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
    exact hnorm L hL
  rw [physical_sphere_annular_expectation A T AC MI n hn R j hj f.val f.property.1 1 hf]
  change |(∫ L,q L*L*areaScaledSphereDensity (G := G) n L ∂μ)-
    ∫ L,q L*L*criticalAnnularDensity (G := G) L ∂μ| ≤ ε
  rw [←integral_sub ha hcrit]
  calc
    _ = |∫ L,q L*L*D L ∂μ| := by simp only [D,mul_sub]
    _ ≤ ∫ L,|q L*L*D L| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun L => q L*L*D L)
    _ ≤ ∫ L,K*(|D L| *L) ∂μ := by
      apply integral_mono_ae (by simpa only [Real.norm_eq_abs] using hi.norm) (hLoss.const_mul K)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
      rw [abs_mul,abs_mul,abs_of_nonneg hL.1]
      calc
        _ = |q L| *(|D L| *L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hBound L) (mul_nonneg (abs_nonneg _) hL.1)
    _ ≤ ε := by
      rw [integral_const_mul]
      exact (le_abs_self _).trans (by simpa only [Real.dist_eq,sub_zero] using hεn.le)

include MI AC in
/-- Both elementary cyclic terms of the finite-sphere arm of W.7. The
source has n+1 cusps and exactly the printed physical area 2π(n-1). -/
theorem actual_sphere_cyclic_uniform_w7 (R : ℝ) (hR : 0 ≤ R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ (j : ℕ), 0 < j → ∀ f : BorelWindowTest R j, (∀ a, |f.val a| ≤ 1) →
      let μ := wpProbability G 0 (n+1)
      let A0 := 2*Real.pi*((n:ℝ)-1)
      let P0 := parabolicWindowFibre R j f.val
      let A1 := (∫ X : G.Moduli 0 (n+1) (fun _ => 0),
        ∑' gamma : SimpleCurve (A.model 0 (n+1) X),
          hyperbolicSignedFibre ((A.model 0 (n+1) X).curves.length gamma.val)
            ((A.model 0 (n+1) X).curves.representative gamma.val).period_pos R j (extendWindowTest f.val) ∂μ)
      |((((n+1:ℕ):ℝ)*P0+A1)/A0)-((1/(2*Real.pi))*P0+
        (∫ L in Icc 0 R, annularWeight R j f.val L*L*criticalAnnularDensity (G := G) L))| ≤ ε := by
  obtain ⟨K,hK,hweights⟩ := all_order_uniform_annular_weights R
  let c (m : ℕ) := (m:ℝ)/(2*Real.pi*((m:ℝ)-2))
  let cCrit := 1/(2*Real.pi)
  have ht : Tendsto (fun m : ℕ => |c m-cCrit| *K) atTop (𝓝 0) := by
    simpa only [c,cCrit,sub_self,abs_zero,zero_mul] using
      ((WP.V5.Stage1.SphereLimit.ambient_sphere_scale_tendsto.sub_const cCrit).abs.mul_const K)
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (actual_sphere_annular_uniform_w7 A T AC MI R hR (ε/2) (by positivity))
  obtain ⟨Np,hNp⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop (max N Np)] with n hn
  intro j hj f hf
  have hAnn := hN (n+1) (by omega) j hj f hf
  have hParT := (hNp (n+1) (by omega)).le
  let P0 := parabolicWindowFibre R j f.val
  have hPar : |c (n+1)*P0-cCrit*P0| ≤ ε/2 := by
    rw [←sub_mul,abs_mul]
    have hb : |P0| ≤ K := (hweights j hj f.val f.property.1 hf).2.1
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
      ((le_abs_self _).trans (by simpa only [Real.dist_eq,sub_zero] using hParT))
  let A1 := (∫ X : G.Moduli 0 (n+1) (fun _ => 0),
    ∑' gamma : SimpleCurve (A.model 0 (n+1) X),
      hyperbolicSignedFibre ((A.model 0 (n+1) X).curves.length gamma.val)
        ((A.model 0 (n+1) X).curves.representative gamma.val).period_pos R j (extendWindowTest f.val)
        ∂wpProbability G 0 (n+1))
  let ACrit := (∫ L in Icc 0 R, annularWeight R j f.val L*L*criticalAnnularDensity (G := G) L)
  let area := 2*Real.pi*((n:ℝ)-1)
  have he : 2*Real.pi*(((n+1:ℕ):ℝ)-2) = area := by
    push_cast
    dsimp only [area]
    ring
  change |A1/(2*Real.pi*(((n+1:ℕ):ℝ)-2))-ACrit| ≤ ε/2 at hAnn
  rw [he] at hAnn
  change |((((n+1:ℕ):ℝ)*P0+A1)/area)-(cCrit*P0+ACrit)| ≤ ε
  rw [add_div]
  have hEq : ((((n+1:ℕ):ℝ)*P0)/area) = c (n+1)*P0 := by
    dsimp only [c]
    rw [he]
    ring
  rw [hEq,add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith)

end WP.V5.Local.SphereFamily
