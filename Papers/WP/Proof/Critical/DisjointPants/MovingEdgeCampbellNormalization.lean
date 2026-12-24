import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCampbellEstimate
import Papers.WP.Proof.Critical.DisjointPants.AllCuspRatios
import Papers.WP.Proof.Spectral.ActualMovingTests.ScaleRegime
import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistCutoffAsymptotic
import Papers.WP.Proof.Spectral.Hecke.Scalar.TailInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The true moving WP label/volume prefactor and normalized sinh
reference needed by the exact factorial Campbell integral (K.9). -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Critical.DisjointPants

open WP WP.External WP.RandomGeometry WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof
open Filter Set Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators ENNReal

universe u v w z

/-- The original finite cusp-pair and WP complementary-volume prefactor.
Its partner is the product reference density 2*sinh(s/2). -/
def movingEdgeCampbellPrefactor {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n r : ℕ) : ℝ :=
  (n.descFactorial (2*r):ℝ)/((2:ℝ)^r*cuspVolume G g n)*cuspVolume G g (n-r)

/-- True relative convergence to the moving normalization, even though
the reference itself vanishes for positive order in the subcritical range. -/
theorem moving_edge_campbell_prefactor_limit {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun g : ℕ => (n g:ℝ)/g) atTop (𝓝 0)) (r : ℕ) :
    Tendsto (fun g => movingEdgeCampbellPrefactor G g (n g) r /
      (edgeIntensityConstant * cuspScale g (n g)^2 / 2)^r) atTop (𝓝 1) := by
  have hn₂ := hn.eventually_ge_atTop (max 1 r)
  have hLabels := pants_fixed_descFactorial_limit (2*r) n hn
  have hVol := cusp_removal_critical P r n hd (hn₂.mono (fun _ h => (le_max_right _ _).trans h))
  have h := hLabels.mul hVol
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [hn₂,eventually_ge_atTop (2:ℕ)] with g hng hg
  have hg₀ : 0 < (g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have hN₀ : 0 < (n g:ℝ) := by exact_mod_cast (show 0<n g by omega)
  have hbase : (2:ℝ)*(edgeIntensityConstant*cuspScale g (n g)^2/2) =
      (n g:ℝ)^2/(8*Real.pi^2*g) := by
    rw [edgeIntensityConstant,cuspScale,div_pow,Real.sq_sqrt hg₀.le]
    ring
  have hPow : (2:ℝ)^r*(edgeIntensityConstant*cuspScale g (n g)^2/2)^r =
      (n g:ℝ)^(2*r)/(8*Real.pi^2*g)^r := by
    rw [←mul_pow,hbase,div_pow,pow_mul]
  have hV : volumeModel P g (n g) ≠ 0 := (volume_pos P g (n g) hg).ne'
  unfold movingEdgeCampbellPrefactor
  rw [Geometry.cuspVolume_eq_volumeModel P G _ _ (by unfold Stable; omega),
    Geometry.cuspVolume_eq_volumeModel P G _ _ (by unfold Stable; omega)]
  rw [show
      ((↑((n g).descFactorial (2*r)):ℝ)/(2^r * volumeModel P g (n g)) *
        volumeModel P g (n g-r))/(edgeIntensityConstant*cuspScale g (n g)^2/2)^r =
        ((↑((n g).descFactorial (2*r)):ℝ)*volumeModel P g (n g-r))/
          ((2^r*(edgeIntensityConstant*cuspScale g (n g)^2/2)^r)*volumeModel P g (n g)) by ring,
    hPow]
  field_simp [hV,hN₀.ne',hg₀.ne',Real.pi_ne_zero]

private theorem sinh_prefix_integral (S : ℝ) (hS : 0 ≤ S) :
    (∫ s in Icc 0 S, Real.sinh (s/2)) = 2*(Real.cosh (S/2)-1) := by
  have hD (s : ℝ) : HasDerivAt (fun x : ℝ => 2*Real.cosh (x/2)) (Real.sinh (s/2)) s := by
    convert (((Real.hasDerivAt_cosh (s/2)).comp s ((hasDerivAt_id s).div_const 2))).const_mul 2 using 1
    simp only [Function.comp_apply,id_eq]
    ring
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hS]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    ((Real.continuous_sinh.comp (continuous_id.div_const 2)).intervalIntegrable _ _)]
  simp only [zero_div,Real.cosh_zero]
  ring

/-- Hyperbolic waist integration on the closed physical interval. -/
theorem moving_edge_sinh_prefix_integral (S : ℝ) (hS : 0 ≤ S) :
    (∫ s in Icc 0 S, Real.sinh (s/2)) = 2*(Real.cosh (S/2)-1) :=
  sinh_prefix_integral S hS

/-- The original one-variable moving reference intensity has the
printed upper-tail mass at the exact inverse waist cutoff. -/
theorem moving_edge_reference_prefix_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun c : ℝ => edgeIntensityConstant*c^2 *
      ∫ s in Icc (0:ℝ) (edgeWaistCutoff a c), Real.sinh (s/2))
      (𝓝[>] (0:ℝ)) (𝓝 (edgeIntensityConstant/a)) := by
  let S := edgeWaistCutoff a
  have hSTop := actual_waist_cutoff_tendsto_atTop a ha
  have hSmall := waist_threshold_scale_tendsto a
  have hDom := hSmall.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))
  have hcPos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  have hC0 : Tendsto (fun c:ℝ => c^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [one_mul] using waist_threshold_scale_tendsto 1
  have hExp : Tendsto (fun c : ℝ => c^2*Real.exp (S c/2)) (𝓝[>] 0) (𝓝 (1/a)) := by
    apply ((actual_waist_leading_limit.comp hSTop).div_const a).congr'
    filter_upwards [hcPos,hDom] with c hc ht
    have he := (actual_waist_threshold_exact a c ha hc ht).2
    change waistProfile (S c)*Real.exp (S c/2)/a = _
    rw [he]
    field_simp [ha.ne']
  have hExpNeg : Tendsto (fun c : ℝ => Real.exp (-(S c/2))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hSTop.atTop_div_const (by norm_num))
  have hR := ((hExp.add (hC0.mul hExpNeg)).sub (hC0.const_mul 2)).const_mul edgeIntensityConstant
  simp only [mul_zero,add_zero,sub_zero,mul_one_div] at hR
  apply hR.congr'
  filter_upwards [hcPos,hDom] with c hc ht
  have hS : 0 < S c := (actual_waist_threshold_exact a c ha hc ht).1
  rw [sinh_prefix_integral _ hS.le,Real.cosh_eq]
  ring

open WP.V5.Spectral.HeckeTailMomentProof in
/-- Exact reference Jacobian at each positive physical deficit threshold,
including the closed finite waist endpoint. -/
theorem moving_edge_physical_sinh_prefix_eq (t : ℝ) (ht : 0<t) (htq : t<1/4) :
    let S := edgeWaistCutoff t 1
    0<S ∧ (∫ s in Icc (0:ℝ) S, 2*Real.sinh (s/2))=2*edgeProfileTailLength t := by
  let S := edgeWaistCutoff t 1
  have hT : t*(1:ℝ)^2<1/4 := by simpa only [one_pow,mul_one] using htq
  obtain ⟨hS,hD⟩ := actual_waist_threshold_exact t 1 ht one_pos hT
  let y := 2*(Real.cosh (S/2)-1)
  have hy : 0≤y := mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_cosh _))
  have hC : Real.cosh (S/2)=2*(Real.cosh (S/4))^2-1 := by
    rw [show S/2=2*(S/4) by ring,Real.cosh_two_mul]
    nlinarith only [Real.cosh_sq_sub_sinh_sq (S/4)]
  have hSqrt : Real.sqrt (4+y)=2*Real.cosh (S/4) := by
    rw [show 4+y=(2*Real.cosh (S/4))^2 by dsimp only [y]; rw [hC]; ring,
      Real.sqrt_sq (by positivity)]
  have hProfile : edgeProfile y=t := by
    rw [edgeProfile,hSqrt]
    change waistProfile S=t
    simpa only [one_pow,mul_one] using hD
  obtain ⟨hR,hLevel,_,_⟩ := actual_edge_tail_exact t ht htq
  have hY : y=edgeProfileTailLength t :=
    edgeProfile_strictAntiOn.injOn hy hR.le (hProfile.trans hLevel.symm)
  refine ⟨hS,?_⟩
  rw [integral_const_mul,sinh_prefix_integral S hS.le,←hY]

end WP.V5.Critical.DisjointPants
