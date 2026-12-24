import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOppositeMeromorphicIdentity

/-! The same upper actual PI solution has zero upper-ray amplitude and the
signed ordered multiplier on the lower ray. Finite horizontal limits exclude
poles of its canonical meromorphic PI composition before values are compared. -/
noncomputable section
namespace WP.Analysis.PainleveActualTwoSector
open Set Filter Complex
open WP.External.PainleveAnalytic
open PainleveBorel PainleveCCHActual PainleveSectorStable PainleveNativeActual
open PainleveOrderedJumpActual
open scoped Topology BoundedContinuousFunction

lemma positive_horizontal_tendsto_punctured (z : ℂ) :
    Tendsto (fun ε : ℝ => (ε : ℂ) + z) (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun ε : ℝ => (ε : ℂ) + z) :=
      Complex.continuous_ofReal.add continuous_const
    simpa only [Complex.ofReal_zero, zero_add] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [mem_compl_iff, mem_singleton_iff, add_eq_right]
    exact Complex.ofReal_ne_zero.mpr hε.ne'

/-- A finite one-sided ordinary limit rules out a pole. Normal form is
essential to infer analyticity of the actual function, not only removability. -/
lemma meromorphicNF_analytic_of_horizontal_limit (f : ℂ → ℂ) (z b : ℂ)
    (hf : MeromorphicNFAt f z)
    (hl : Tendsto (fun ε : ℝ => f ((ε : ℂ) + z)) (𝓝[>] (0 : ℝ)) (𝓝 b)) :
    AnalyticAt ℂ f z := by
  rcases meromorphicNFAt_iff_analyticAt_or.mp hf with ha | ⟨_, hp, _⟩
  · exact ha
  · have hinf := tendsto_norm_cobounded_atTop.comp
      ((tendsto_cobounded_of_meromorphicOrderAt_neg hp).comp
        (positive_horizontal_tendsto_punctured z))
    exact (not_tendsto_nhds_of_tendsto_atTop hinf ‖b‖ hl.norm).elim

lemma actual_upper_lower_boundary_regular {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ)
    (ga : AnalyticOnNhd ℂ g (bridgeDomain .lower R))
    (gc : ContinuousOn g (stableWedge .lower R))
    (K : ℝ) (heq : ∀ t : ℝ, K ≤ t → actualNativeSolution .upper (t : ℂ) = g (t : ℂ))
    {t : ℝ} (ht : R < t) :
    AnalyticAt ℂ (actualNativeSolution .upper) (ray (sideSign .lower * Real.pi / 2) t) ∧
      actualNativeSolution .upper (ray (sideSign .lower * Real.pi / 2) t) =
        g (ray (sideSign .lower * Real.pi / 2) t) := by
  let z := ray (sideSign .lower * Real.pi / 2) t
  let u : ℝ → ℂ := fun ε => (ε : ℂ) + z
  let f : ℂ → ℂ := fun x => actualNativePI .upper (coordinate x)
  let v : ℂ → ℂ := fun x => (g x + 1 - 4 / (25 * x ^ 2)) * fifthRoot x ^ 2
  have hzQ : z ∈ stableWedge .lower R := selectedRay_mem_stableWedge .lower hR ht.le
  have hzS : z / (PainleveNativeActual.action : ℂ) ∈ slitPlane :=
    nativeDomain_coordinate_slit .lower (by positivity) hR
      (selected_mem_nativeDomain .lower ht)
  have hz0 : z ≠ 0 := slit_input_ne_zero hzS
  have hu := (positive_horizontal_tendsto_punctured z).mono_right nhdsWithin_le_nhds
  have huQ : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝[stableWedge .lower R] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hu, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp [u]
    rw [add_comm]
    exact stableWedge_horizontal hzQ hε.le
  have hv : ContinuousWithinAt v (stableWedge .lower R) z := by
    have hc : AnalyticAt ℂ (fun x : ℂ => (4 : ℂ) / (25 * x ^ 2)) z :=
      analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0))
    exact (((gc z hzQ).add continuousWithinAt_const).sub hc.continuousAt.continuousWithinAt).mul
      ((fifthRoot_analyticAt z hzS).pow 2).continuousAt.continuousWithinAt
  have hevent : (fun ε : ℝ => f (u ε)) =ᶠ[𝓝[>] (0 : ℝ)] fun ε => v (u ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact actual_upper_pi_lower_bridge hR g ga K heq
      (selected_positive_shift_mem_bridgeDomain .lower ht hε)
  have hflim : Tendsto (fun ε : ℝ => f (u ε)) (𝓝[>] (0 : ℝ)) (𝓝 (v z)) :=
    (hv.tendsto.comp huQ).congr' hevent.symm
  have hf : MeromorphicNFAt f z :=
    (meromorphicNFAt_comp_iff_of_deriv_ne_zero (coordinate_analyticAt z hzS)
      (coordinate_deriv_ne_zero z hz0 hzS)).mpr
        (actualNativePI_meromorphic .upper (mem_univ _))
  have hfa := meromorphicNF_analytic_of_horizontal_limit f z (v z) hf hflim
  have hpi : AnalyticAt ℂ (actualNativePI .upper) (coordinate z) :=
    (analyticAt_comp_iff_of_deriv_ne_zero (coordinate_analyticAt z hzS)
      (coordinate_deriv_ne_zero z hz0 hzS)).mp hfa
  have hval : f z = v z := tendsto_nhds_unique (hfa.continuousAt.tendsto.comp hu) hflim
  refine ⟨nativeTransform_analyticAt (actualNativePI .upper) z hz0 hzS hpi, ?_⟩
  change f z / fifthRoot z ^ 2 - 1 + 4 / (25 * z ^ 2) = g z
  rw [hval]
  dsimp only [v]
  field_simp [fifthRoot_ne_zero z]
  ring

lemma ray_positive_imaginary (t : ℝ) : ray (sideSign .upper * Real.pi / 2) t = (t : ℂ) * I := by
  apply Complex.ext <;> simp [ray, sideSign, Complex.exp_re, Complex.exp_im]

lemma ray_negative_imaginary (t : ℝ) : ray (sideSign .lower * Real.pi / 2) t = -(t : ℂ) * I := by
  apply Complex.ext <;> simp [ray, sideSign, Complex.exp_re, Complex.exp_im, neg_div]

/-- In particular the lower-ray value is an ordinary analytic value of the
same global PI solution, never its default totalized value at a pole. -/
theorem actual_upper_negative_imaginary_regular :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T < t →
      AnalyticAt ℂ (actualNativeSolution .upper) (-(t : ℂ) * I) ∧
      AnalyticAt ℂ (actualNativePI .upper) (coordinate (-(t : ℂ) * I)) := by
  obtain ⟨R, hR, A, ha, hc, ⟨K, _, heq⟩, _⟩ := exists_actual_opposite_stableFamily
  refine ⟨R, hR, ?_⟩
  intro t ht
  have hga := ha.mono (bridgeDomain_subset_interior .lower hR le_rfl)
  have hr := (actual_upper_lower_boundary_regular hR (stableNativeCandidate A) hga hc K heq ht).1
  rw [ray_negative_imaginary] at hr
  have hs := nativeDomain_coordinate_slit .lower (by positivity) hR
    (selected_mem_nativeDomain .lower ht)
  rw [ray_negative_imaginary] at hs
  exact ⟨hr, nativeTransform_analytic_recovers (actualNativePI .upper) _
    (slit_input_ne_zero hs) hs hr⟩

theorem actual_upper_positive_imaginary_amplitude :
    Tendsto (fun t : ℝ => sqrt ((t : ℂ) * I) * exp ((t : ℂ) * I) *
      actualNativeSolution .upper ((t : ℂ) * I)) atTop (𝓝 0) := by
  simpa only [ray_positive_imaginary] using actualNativeSolution_selected_amplitude_zero .upper

theorem actual_upper_negative_imaginary_amplitude :
    Tendsto (fun t : ℝ => sqrt (-(t : ℂ) * I) * exp (-(t : ℂ) * I) *
      actualNativeSolution .upper (-(t : ℂ) * I)) atTop (𝓝 nativeStokesMultiplier) := by
  obtain ⟨R, hR, A, ha, hc, ⟨K, _, heq⟩, hl⟩ := exists_actual_opposite_stableFamily
  have hga := ha.mono (bridgeDomain_subset_interior .lower hR le_rfl)
  have hsub : Tendsto (fun t : ↥(Ici R) =>
      sqrt (ray (sideSign .lower * Real.pi / 2) t) *
        exp (ray (sideSign .lower * Real.pi / 2) t) *
        stableNativeCandidate A (ray (sideSign .lower * Real.pi / 2) t))
      atTop (𝓝 nativeStokesMultiplier) := by
    rw [atTop_Ici_eq R]
    exact hl
  have hfull := (tendsto_comp_val_Ici_atTop (a := R)
    (f := fun t : ℝ => sqrt (ray (sideSign .lower * Real.pi / 2) t) *
      exp (ray (sideSign .lower * Real.pi / 2) t) *
      stableNativeCandidate A (ray (sideSign .lower * Real.pi / 2) t))).mp hsub
  apply hfull.congr'
  filter_upwards [eventually_gt_atTop R] with t ht
  rw [← (actual_upper_lower_boundary_regular hR (stableNativeCandidate A) hga hc K heq ht).2,
    ray_negative_imaginary]

theorem actual_upper_two_sector_amplitudes :
    Tendsto (fun t : ℝ => sqrt ((t : ℂ) * I) * exp ((t : ℂ) * I) *
      actualNativeSolution .upper ((t : ℂ) * I)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => sqrt (-(t : ℂ) * I) * exp (-(t : ℂ) * I) *
      actualNativeSolution .upper (-(t : ℂ) * I)) atTop (𝓝 nativeStokesMultiplier) :=
  ⟨actual_upper_positive_imaginary_amplitude, actual_upper_negative_imaginary_amplitude⟩

end WP.Analysis.PainleveActualTwoSector
