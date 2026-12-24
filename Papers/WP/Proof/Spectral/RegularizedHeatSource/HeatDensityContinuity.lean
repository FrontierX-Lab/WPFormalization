import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceCompactTimeL1
import Papers.WP.Proof.Spectral.RegularizedGeometricFunctional.Continuity

/-! Varying the paper density parameter on compact sets: the canonical
heat limit is a uniform Gaussian-tail limit of continuous compact tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment
open WP.V5.Stage1.RegularizedGeometric SimpleHeat WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal

/-- A native integer sequence realizing every allowed nonnegative density.
Both the endpoint θ=0 and finite positive ratios use the paper normalization. -/
theorem exists_cusp_genus_ratio_sequence (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ gs ns : ℕ → ℕ, Tendsto ns atTop atTop ∧
      Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ) := by
  let ns (i : ℕ) := i+3
  let gs (i : ℕ) := ⌊θ*(ns i:ℝ)⌋₊
  have hn : Tendsto ns atTop atTop := tendsto_add_atTop_nat 3
  refine ⟨gs,ns,hn,?_⟩
  have he (i : ℕ) : 0 ≤ θ-(gs i:ℝ)/(ns i:ℝ) ∧
      θ-(gs i:ℝ)/(ns i:ℝ) ≤ 1/(ns i:ℝ) := by
    have hN : 0 < (ns i:ℝ) := by dsimp [ns]; positivity
    have hu : (gs i:ℝ) ≤ θ*(ns i:ℝ) := Nat.floor_le (mul_nonneg hθ hN.le)
    have hl : θ*(ns i:ℝ)<(gs i:ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ hN).mpr hu),?_⟩
    rw [←mul_div_cancel_right₀ θ hN.ne',←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  have hT := (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop (1:ℝ)
  have h0 : Tendsto (fun i => θ-(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun i=> (he i).1)) (Eventually.of_forall (fun i=> (he i).2)) hT
  have hh := (tendsto_const_nhds (x:=θ)).sub h0
  simpa only [sub_sub_cancel,sub_zero] using hh

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
  (N : NativeBorderedFamilySource S M)

include N in
private theorem wp_heat_cutoff_continuousOn (R : ℝ) (hR : 2≤R) (z : ℂ) :
    ContinuousOn (fun θ : ℝ => wpHeatCutoffValue M θ R z) (Ici 0) := by
  let f := heatCutoffTestRe R hR z
  let g := heatCutoffTestIm R hR z
  have hout (x : ℝ) (hx : R+1 < |x|) : heatCutoff R hR x = 0 := by
    apply (heatCutoff R hR).zero_of_le_dist
    change R+1 ≤ dist x (0:ℝ)
    simpa only [dist_zero_right,Real.norm_eq_abs] using hx.le
  have hf := heatCutoffTestRe_contDiff R hR z
  have hg := heatCutoffTestIm_contDiff R hR z
  obtain ⟨Bf,hfB⟩ := compact_HuangTest f (R+1) (by linarith) hf.continuous
    (heatCutoffTestRe_even R hR z) (fun x hx => by simp [f,heatCutoffTestRe,hout x hx])
  obtain ⟨Bg,hgB⟩ := compact_HuangTest g (R+1) (by linarith) hg.continuous
    (heatCutoffTestIm_even R hR z) (fun x hx => by simp [g,heatCutoffTestIm,hout x hx])
  have hF := geometricFunctional_continuousOn_source M W S N f hf (heatCutoffTestRe_compact R hR z)
    (heatCutoffTestRe_even R hR z) (R+1) Bf hfB
  have hG := geometricFunctional_continuousOn_source M W S N g hg (heatCutoffTestIm_compact R hR z)
    (heatCutoffTestIm_even R hR z) (R+1) Bg hgB
  simp only [wpHeatCutoffValue,dite_eq_left hR]
  exact (Complex.continuous_ofReal.comp_continuousOn hF).add
    ((Complex.continuous_ofReal.comp_continuousOn hG).mul_const Complex.I)

variable (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
  (AC : AmbientCurveCompatibility A T)

include N MI AC in
/-- The original Gaussian cutoff error is uniform in density on every
compact interval. Surface normalization uses the actual n in each type. -/
theorem wp_heat_density_gaussian_cutoff (a : ℝ) (ha : 0≤a) (z : ℂ) (hz : 0<z.re) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ θ ∈ Icc (0:ℝ) a, ∀ R : ℝ, 2≤R →
      ‖wpRegularizedHeatLimit M θ z -
        ((((2*Real.pi*(1+2*θ)):ℝ):ℂ)*hyperbolicPlaneHeatDensity z+wpHeatCutoffValue M θ R z)‖ ≤
        C*Real.exp (-c*R^2) := by
  obtain ⟨C,c,hC,hc',hGauss⟩ := actual_wp_normalized_heat_orbital_gaussian_tail W {z} isCompact_singleton
    (by intro w hw; simpa only [mem_singleton_iff.mp hw] using hz) (a+1) (by positivity)
  refine ⟨C,c,hC,hc',?_⟩
  intro θ hθ R hR
  obtain ⟨gs,ns,hn,hRate⟩ := exists_cusp_genus_ratio_sequence θ hθ.1
  obtain ⟨L,hcut,hI,hLW⟩ := actual_wp_full_heat_orbital_L1 W T MI AC S M N gs ns hn θ hθ.1 hRate z hz
  obtain ⟨hIK,hLK⟩ := actual_wp_compact_heat_orbital_L1 W T MI AC S M N gs ns hn θ hθ.1 hRate R hR z
  let Lk := wpHeatCutoffValue M θ R z
  have hLk : Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _=>0),
      ‖actualWpCompactHeatOrbital W X R hR z/(ns i:ℂ)-Lk‖ ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
    simpa only [Lk,wpHeatCutoffValue,dite_eq_left hR] using hLK
  have hL : ∃ L : ℂ, Tendsto (fun R => wpHeatCutoffValue M θ R z) atTop (𝓝 L) := ⟨L,hcut⟩
  rw [wpRegularizedHeatLimit,dite_eq_left hL,tendsto_nhds_unique hL.choose_spec hcut]
  rw [add_sub_add_left_eq_sub]
  have hL1 := (hLW.add hLk).add_const (C*Real.exp (-c*R^2))
  rw [zero_add,zero_add] at hL1
  apply ge_of_tendsto hL1
  have hLt : θ < a+1 := lt_of_le_of_lt hθ.2 (by linarith)
  filter_upwards [hn.eventually_ge_atTop 3,hI,hIK,hRate.eventually_le_const hLt] with i hni hi hiK hr
  let _ := positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable; omega) (by omega)
  exact integral_dist_bound (wpProbability G (gs i) (ns i)) hi hiK L Lk _ (fun X =>
    hGauss hr X R hR z (by simp))

include N MI AC in
/-- Each canonical complex heat parameter function is continuous in the
whole nonnegative density range, including the cusp-dominated endpoint. -/
theorem wp_regularized_heat_density_continuousOn (z : ℂ) (hz : 0<z.re) :
    ContinuousOn (fun θ : ℝ => wpRegularizedHeatLimit M θ z) (Ici 0) := by
  have hIcc (b : ℝ) (hb : 0≤b) : ContinuousOn (fun θ : ℝ => wpRegularizedHeatLimit M θ z) (Icc 0 b) := by
    obtain ⟨C,c,hC,hc',hB⟩ := wp_heat_density_gaussian_cutoff W S M N T MI AC b hb z hz
    let f (R θ : ℝ) := (((2*Real.pi*(1+2*θ)):ℝ):ℂ)*hyperbolicPlaneHeatDensity z+wpHeatCutoffValue M θ R z
    have hU : TendstoUniformlyOn f (fun θ => wpRegularizedHeatLimit M θ z) atTop (Icc 0 b) := by
      apply Metric.tendstoUniformlyOn_iff.2
      intro ε hε
      have hExp : Tendsto (fun R : ℝ => Real.exp (-c*R^2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_const_mul_pow_atTop (by norm_num) (neg_neg_of_pos hc'))
      have hT := hExp.const_mul C
      rw [mul_zero] at hT
      filter_upwards [eventually_ge_atTop (2:ℝ),hT.eventually_lt_const hε] with R hR hεR θ hθ
      rw [dist_eq_norm]
      exact (hB θ hθ R hR).trans_lt hεR
    apply hU.continuousOn
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
    have hA : Continuous (fun θ : ℝ => (((2*Real.pi*(1+2*θ)):ℝ):ℂ)*hyperbolicPlaneHeatDensity z) := by fun_prop
    exact hA.continuousOn.add ((wp_heat_cutoff_continuousOn W S M N R hR z).mono (fun _ h => h.1))
  intro θ hθ
  have hθ' : 0≤θ := hθ
  have hI := hIcc (θ+1) (by linarith : 0≤θ+1) θ ⟨hθ,by linarith⟩
  unfold ContinuousWithinAt at hI ⊢
  rw [show Icc (0:ℝ) (θ+1) = Ici 0 ∩ Iic (θ+1) from rfl,
    inter_comm, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (show θ<θ+1 by linarith)))] at hI
  exact hI

end WP.V5.Stage1.RegularizedHeat
