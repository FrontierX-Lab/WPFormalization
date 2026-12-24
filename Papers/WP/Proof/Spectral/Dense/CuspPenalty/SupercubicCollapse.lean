import Papers.WP.Proof.Spectral.Dense.CuspPenalty.FinitePunctureGenusBound
import Papers.WP.Proof.Probability.GenericVagueLocalization

/-! The deterministic finite-genus branch of Appendix P.2. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Classical ENNReal NNReal UpperHalfPlane MatrixGroups Topology CompactlySupported

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.DenseShifts WP.V5.DenseCapCount WP.V5.DenseScales
universe u v w

/-- In the supercubic branch the genus bound vanishes at the original
spectral scale. The deterministic scale statement uses only dense growth. -/
theorem supercubic_genus_spectral_scale_tendsto_zero (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n)
    (hSuper : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop atTop) :
    Tendsto (fun g => supercriticalScale P g (n g)*((g:ℝ)/(n g:ℝ))) atTop (𝓝 0) := by
  let x := fun g => supercriticalScale P g (n g)*((g:ℝ)/(n g:ℝ))
  have ht := (actual_A_fourth_scale P n hn).mul hSuper.inv_tendsto_atTop
  rw [mul_zero] at ht
  have hx4 : Tendsto (fun g => (x g)^4) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hng
    have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
    have hnR : (0:ℝ)<n g := by exact_mod_cast (show 0<n g by omega)
    simp only [Pi.inv_apply,inv_div,x]
    field_simp [hgR.ne',hnR.ne']
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
    (Real.continuous_sqrt.continuousAt.tendsto.comp hx4)
  simp only [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards with g
  have hx : 0 ≤ x g := by dsimp only [x]; positivity [supercriticalScale_nonnegative P g (n g)]
  change Real.sqrt (Real.sqrt ((x g)^4)) = x g
  rw [show (x g)^4=((x g)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hx]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
  (Reg : SpectralClassicalRegularity W hG)

/-- The original supercubic conclusion in (18.2), in its exact count form.
For every positive fixed normalized threshold, eventually every surface has
at least the fixed number of positive eigenvalues in that window. -/
theorem source_supercubic_scaled_levels_collapse
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hSuper : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop atTop)
    (j : ℕ) (M : ℝ≥0) (hM : 0 < M) :
    ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0),
      j ≤ (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count ℝ≥0 (nnrealPrefixWindow M) := by
  obtain ⟨c,hc0,hCount⟩ := source_positive_count_from_finite_puncture_genus W hG hClassical
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have hP : 0 < physicalP := by unfold physicalP; positivity
  let a := fun g => supercriticalScale P g (n g)
  have hS := (actual_cusp_zero_microscopic_scale P n hn).1
  have hn₂ := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hA : Tendsto a atTop atTop := by
    apply ((actual_scale_quotient_tendsto P n hn₂).pos_mul_atTop hP hS).congr'
    filter_upwards [hS.eventually_gt_atTop 0] with g hg
    exact div_mul_cancel₀ _ hg.ne'
  let x := fun g => a g*((g:ℝ)/(n g:ℝ))
  have hx := supercubic_genus_spectral_scale_tendsto_zero P n hn hSuper
  let d := ((j+1:ℕ):ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  let q := c*(M:ℝ)*Real.pi/d
  have hq : 0 < q := by dsimp [q]; positivity
  have hX : ∀ᶠ g in atTop, x g < q := hx.eventually_lt_const hq
  have ht := (hA.const_div_atTop (M:ℝ)).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  filter_upwards [hA.eventually_gt_atTop 0,hX,ht,eventually_ge_atTop (1:ℕ),hn₂]
    with g hag hXg ht4 hg hng
  intro X
  have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hgp : (0:ℝ)<g := zero_lt_one.trans_le hgR
  have hnp : (0:ℝ)<n g := by exact_mod_cast (show 0<n g by omega)
  let t := (M:ℝ)/a g
  have htp : 0 < t := div_pos hMr hag
  have hD : d*(a g*(g:ℝ)) ≤ c*(M:ℝ)*Real.pi*(n g:ℝ) := by
    have h := (le_div_iff₀ hd).mp hXg.le
    change (a g*((g:ℝ)/(n g:ℝ)))*d ≤ _ at h
    have hh := mul_le_mul_of_nonneg_right h hnp.le
    have he : a g*((g:ℝ)/(n g:ℝ))*d*(n g:ℝ) = d*(a g*(g:ℝ)) := by
      field_simp [hnp.ne']
    exact he ▸ hh
  have hRatio : d ≤ c*t*(2*Real.pi*(2*(g:ℝ)-2+(n g:ℝ)))/((g:ℝ)+1) := by
    apply (le_div_iff₀ (by positivity : 0<(g:ℝ)+1)).mpr
    calc
      _ ≤ d*(2*(g:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ ≤ c*t*(2*Real.pi*(n g:ℝ)) := by
        calc
          _ = d*(a g*(g:ℝ))*(2/a g) := by field_simp [hag.ne']
          _ ≤ c*(M:ℝ)*Real.pi*(n g:ℝ)*(2/a g) :=
            mul_le_mul_of_nonneg_right hD (by positivity)
          _ = _ := by dsimp only [t]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc0.le htp.le)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hs : Stable g (n g) := by unfold Stable; omega
  have hN := hCount g (n g) hs (by omega) X t htp ht4 j hRatio
  let f := scaleEnergy (a g) hag.le
  have hf : Measurable f := (measurable_const.mul measurable_subtype_coe).subtype_mk
  have hp : f ⁻¹' Iic M = {e : ActualOperator.LowEnergy | e.val ≤ t} := by
    ext e
    change a g*e.val ≤ (M:ℝ) ↔ e.val ≤ (M:ℝ)/a g
    rw [le_div_iff₀ hag,mul_comm]
  have hν : (j:ℝ≥0∞) ≤ (sourceDenseSpectrumPointAg W hG Reg g (n g) X).toMeasure (Iic M) := by
    rw [sourceDenseSpectrumPointAg_eq_source W hG Reg g (n g) hg hng X hs]
    change _ ≤ ((actualLowVariable (literalFamily W hG g (n g) hs) X).map f) (Iic M)
    rwa [Measure.map_apply hf measurableSet_Iic,hp]
  have hspec := (sourceDenseSpectrumPointAg W hG Reg g (n g) X).count_spec ℝ≥0 (nnrealPrefixWindow M)
  change (sourceDenseSpectrumPointAg W hG Reg g (n g) X).toMeasure (Iic M) = _ at hspec
  rw [hspec] at hν
  exact_mod_cast hν


/-- The original unit spectral prefix counts are uniformly bounded on
each compact set in the vague topology. This same compact test applies
to all the probabilistic branches of Theorem 18.1. -/
theorem exists_unit_prefix_count_bound_on_compact (K : Set (PointMeasure ℝ≥0))
    (hK : IsCompact K) :
    ∃ j : ℕ, ∀ ξ ∈ K, ξ.count ℝ≥0 (nnrealPrefixWindow 1) < j := by
  have hPrefix : IsCompact (Iic (1:ℝ≥0)) := by
    simpa only [Icc_bot] using (isCompact_Icc (a := (⊥:ℝ≥0)) (b := 1))
  obtain ⟨χ,hNonneg,hOne⟩ := exists_genericVagueCutoff hPrefix
  let F := fun ξ : PointMeasure ℝ≥0 => ∫ x, χ x ∂ξ.toMeasure
  have hF : Continuous F := by
    change Continuous ((fun h : C_c(ℝ≥0,ℝ) → ℝ => h χ) ∘
      (fun ξ : PointMeasure ℝ≥0 => fun f : C_c(ℝ≥0,ℝ) => ∫ x, f x ∂ξ.toMeasure))
    exact (continuous_apply χ).comp continuous_induced_dom
  obtain ⟨D,hD⟩ := (hK.image hF).bddAbove
  obtain ⟨j,hj⟩ := exists_nat_gt D
  have hCount (ξ : PointMeasure ℝ≥0) :
      (ξ.count ℝ≥0 (nnrealPrefixWindow 1):ℝ) ≤ F ξ := by
    let f : ℝ≥0 → ℝ := (Iic (1:ℝ≥0)).indicator 1
    have hχ : Integrable (fun x : ℝ≥0 => χ x) ξ.toMeasure :=
      χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
    have hDom : ∀ x, f x ≤ χ x := by
      intro x
      by_cases hx : x ∈ Iic (1:ℝ≥0)
      · simp only [f,indicator_of_mem hx,hOne hx,le_refl]
      · simp only [f,indicator_of_notMem hx]
        exact hNonneg x
    have hZero : ∀ x, 0 ≤ f x := fun x => indicator_nonneg (fun _ _ => zero_le_one) _
    have hi := integral_mono_of_nonneg (Eventually.of_forall hZero) hχ
      (Eventually.of_forall hDom)
    change (∫ x, (Iic (1:ℝ≥0)).indicator 1 x ∂ξ.toMeasure) ≤ F ξ at hi
    rw [integral_indicator_one measurableSet_Iic,measureReal_def] at hi
    have hSpec := ξ.count_spec ℝ≥0 (nnrealPrefixWindow 1)
    change ξ.toMeasure (Iic 1) = _ at hSpec
    simpa only [hSpec, ENNReal.toReal_natCast] using hi
  refine ⟨j,?_⟩
  intro ξ hξ
  exact_mod_cast (hCount ξ).trans_lt ((hD (mem_image_of_mem F hξ)).trans_lt hj)

/-- The actual laws escape every compact set of the point-measure space
in the supercubic case. This is the non-tightness conclusion for that branch
of Theorem 18.1, using a genuine compact continuous spectral test. -/
theorem source_supercubic_no_compact_spectral_mass
    (hClassical : FinitePunctureNegativeFormBound W hG)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hSuper : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop atTop)
    (K : Set (PointMeasure ℝ≥0)) (hK : IsCompact K) :
    ∀ᶠ g in atTop, wpProbability G g (n g)
      {X | sourceDenseSpectrumPointAg W hG Reg g (n g) X ∈ K} = 0 := by
  obtain ⟨j,hj⟩ := exists_unit_prefix_count_bound_on_compact K hK
  filter_upwards [source_supercubic_scaled_levels_collapse W hG Reg hClassical n hn hSuper j
    1 (by norm_num)] with g hg
  have hEmpty : {X : G.Moduli g (n g) (fun _ => 0) |
      sourceDenseSpectrumPointAg W hG Reg g (n g) X ∈ K} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro X hX
    exact (not_le_of_gt (hj _ hX)) (hg X)
  rw [hEmpty,measure_empty]

end WP.V5.DenseGeometry
