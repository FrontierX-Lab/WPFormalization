import Papers.WP.Proof.Geometry.HyperbolicCutoffSmoothing.UpperAveraging
import Papers.WP.Proof.Geometry.ActualCuspCutoff.QuotientHeatOutput

/-! Compact radial regularization on the original quotient. The scale and Lipschitz
constant are independent of the lattice, even inside the thin part. The kernel used
here has bounded support. No identity with the heat semigroup is asserted. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped UpperHalfPlane MatrixGroups ENNReal ContDiff
namespace WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Spectral.PlanarCutoffs

theorem kernel_profile (p q : ℍ) : kernel p q = normalizedProfile (Real.cosh (dist p q)) := by
  rw [kernel_eq_complexKernel, complexKernel, radialPhase_eq_cosh]

def radialDensity (p q : ℍ) : ℝ≥0∞ := ENNReal.ofReal (kernel p q)

def radialLaw (p : ℍ) : Measure ℍ := volume.withDensity (radialDensity p)

theorem radialDensity_measurable : Measurable (Function.uncurry radialDensity) := by
  have hc : Continuous (fun x : ℍ × ℍ => kernel x.1 x.2) := by
    simp_rw [kernel_profile]
    exact normalizedProfile_smooth.continuous.comp
      (Real.continuous_cosh.comp (continuous_fst.dist continuous_snd))
  exact hc.measurable.ennreal_ofReal

theorem radialDensity_measurable_at (p : ℍ) : Measurable (radialDensity p) := by
  have hc : Continuous (kernel p) := by
    simp_rw [show kernel p = fun w => normalizedProfile (Real.cosh (dist p w))
      from funext (kernel_profile p)]
    exact normalizedProfile_smooth.continuous.comp
      (Real.continuous_cosh.comp (continuous_const.dist continuous_id))
  exact hc.measurable.ennreal_ofReal

theorem radialDensity_symm (p q : ℍ) : radialDensity p q = radialDensity q p := by
  simp only [radialDensity, kernel_profile, dist_comm p q]

theorem radialLaw_prob (p : ℍ) : IsProbabilityMeasure (radialLaw p) := by
  constructor
  rw [radialLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ q, ENNReal.ofReal (kernel p q)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (kernel_integrable p)
    (Eventually.of_forall (kernel_nonneg p)), kernel_integral_eq_one, ENNReal.ofReal_one]

private theorem action_preserves (A : SL(2, ℝ)) :
    MeasurePreserving (fun p : ℍ => A • p) volume volume :=
  OrbitSurface.measurePreserving_action (⊤ : Subgroup SL(2, ℝ)) ⟨A, trivial⟩

theorem radialLaw_transport (A : SL(2, ℝ)) (p : ℍ) :
    radialLaw (A • p) = Measure.map (fun z => A • z) (radialLaw p) := by
  have h := action_preserves A
  have hm : Measurable (radialDensity (A • p)) :=
    radialDensity_measurable_at _
  ext s hs
  rw [Measure.map_apply h.measurable hs, radialLaw, radialLaw, withDensity_apply _ hs,
    withDensity_apply _ (h.measurable hs), ← h.setLIntegral_comp_preimage hs hm]
  simp only [radialDensity, kernel_invariant]

private lemma radius_three {p q : ℍ} (h : 3 ≤ dist p q) : kernel p q = 0 := by
  rw [kernel_profile]
  apply normalizedProfile_zero
  apply cosh_three_gt_two.le.trans
  rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  exact h

theorem kernel_lipschitz :
    ∃ K : NNReal, ∀ p q w : ℍ, |kernel p w - kernel q w| ≤ K * dist p q := by
  let b := fun t : ℝ => normalizedProfile (Real.cosh t)
  have hb : ContDiff ℝ ∞ b := normalizedProfile_smooth.comp Real.contDiff_cosh
  obtain ⟨K, hK⟩ := hb.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (0 : ℝ) 3) isCompact_Icc
  have h (p w : ℍ) : kernel p w = b (min (dist p w) 3) := by
    rcases le_total (dist p w) 3 with h | h
    · rw [min_eq_left h, kernel_profile]
    · rw [min_eq_right h, radius_three h]
      exact (normalizedProfile_zero cosh_three_gt_two.le).symm
  refine ⟨K, fun p q w => ?_⟩
  have hr : LipschitzWith 1 (fun p : ℍ => dist p w) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using dist_dist_dist_le_left x y w
  have hm (x : ℍ) : min (dist x w) 3 ∈ Icc (0 : ℝ) 3 :=
    ⟨le_min dist_nonneg (by norm_num), min_le_right _ _⟩
  rw [h, h, ← Real.dist_eq]
  apply (hK.dist_le_mul _ (hm p) _ (hm q)).trans
  exact mul_le_mul_of_nonneg_left (by simpa using (hr.min_const 3).dist_le_mul p q) K.2

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]

def radialOutput (f : OrbitSurface Γ → ℝ) : OrbitSurface Γ → ℝ :=
  oldQuotientHeatOutput Γ radialLaw f

omit [DiscreteTopology Γ] in
theorem radialOutput_range (f : OrbitSurface Γ → ℝ) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (q : OrbitSurface Γ) : radialOutput Γ f q ∈ Icc (0 : ℝ) 1 := by
  apply old_quotient_heat_output_range Γ radialLaw f hf q
  obtain ⟨p, rfl⟩ := OrbitSurface.projection_surjective Γ q
  rw [old_quotient_heat_kernel_projection Γ radialLaw radialLaw_transport]
  exact (Measure.isProbabilityMeasure_map_iff
    (OrbitSurface.measurable_projection Γ).aemeasurable).mpr (radialLaw_prob p)

omit [DiscreteTopology Γ] in
theorem radialOutput_lift (f : OrbitSurface Γ → ℝ) (hm : Measurable f)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (p : ℍ) :
    radialOutput Γ f (OrbitSurface.projection Γ p) =
      average (f ∘ OrbitSurface.projection Γ) p := by
  have hk : Measurable (radialDensity p) :=
    radialDensity_measurable_at _
  have hπ := OrbitSurface.measurable_projection Γ
  unfold radialOutput oldQuotientHeatOutput average
  simp only [Function.comp_apply]
  rw [old_quotient_heat_kernel_projection Γ radialLaw radialLaw_transport,
    lintegral_map hm.ennreal_ofReal hπ, radialLaw,
    lintegral_withDensity_eq_lintegral_mul volume hk
      (g := fun a => ENNReal.ofReal (f (OrbitSurface.projection Γ a)))
      ((hm.comp hπ).ennreal_ofReal)]
  symm
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun w => mul_nonneg (kernel_nonneg p w) (hf _).1)
    ((kernel_integrable p).aestronglyMeasurable.mul (hm.comp hπ).aestronglyMeasurable)]
  simp only [Pi.mul_apply, radialDensity,
    ENNReal.ofReal_mul (kernel_nonneg p _)]

theorem radialOutput_plateau (f : OrbitSurface Γ → ℝ) (hm : Measurable f)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (q : OrbitSurface Γ)
    (h : ∀ y ∈ ball q 3, f y = 1) : radialOutput Γ f q = 1 := by
  obtain ⟨p, rfl⟩ := OrbitSurface.projection_surjective Γ q
  rw [radialOutput_lift Γ f hm hf, average, ← kernel_integral_eq_one p]
  apply integral_congr_ae
  filter_upwards [] with w
  by_cases hw : dist p w < 3
  · have hi := h _ (mem_ball.mpr ((OrbitSurface.dist_projection_le Γ w p).trans_lt
        (by rwa [dist_comm])))
    simp only [Function.comp_apply, hi, mul_one]
  · rw [radius_three (le_of_not_gt hw), zero_mul]

private theorem ball_volume (p : ℍ) :
    (volume : Measure ℍ).real (closedBall p 4) =
      (volume : Measure ℍ).real (closedBall UpperHalfPlane.I 4) := by
  obtain ⟨A, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I p
  have h : (fun q : ℍ => A • q) ⁻¹' closedBall (A • UpperHalfPlane.I) 4 =
      closedBall UpperHalfPlane.I 4 := by
    ext q
    simp only [mem_preimage, mem_closedBall, (isometry_smul ℍ A).dist_eq]
  rw [← (action_preserves A).measureReal_preimage measurableSet_closedBall.nullMeasurableSet, h]

private theorem average_bound (K : NNReal)
    (hK : ∀ p q w : ℍ, |kernel p w - kernel q w| ≤ K * dist p q)
    (f : ℍ → ℝ) (hm : Measurable f) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (p q : ℍ) (hpq : dist p q ≤ 1) :
    dist (average f p) (average f q) ≤
      (K : ℝ) * (volume : Measure ℍ).real (closedBall UpperHalfPlane.I 4) * dist p q := by
  have hb (x : ℍ) : ‖f x‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]; exact (hf x).2
  have hi (x : ℍ) := (kernel_integrable x).mul_bdd hm.aestronglyMeasurable
    (Eventually.of_forall hb)
  let d := fun w => kernel p w * f w - kernel q w * f w
  have hd : ∀ w, w ∉ closedBall p 4 → d w = 0 := by
    intro w hw
    have hw' : 4 < dist p w := by simpa [mem_closedBall, dist_comm] using hw
    have hq : 3 ≤ dist q w := by linarith [dist_triangle p q w]
    simp only [d, radius_three hq, radius_three (show 3 ≤ dist p w by linarith), zero_mul, sub_self]
  rw [dist_eq_norm, average, average, ← integral_sub (hi p) (hi q)]
  change ‖∫ w, d w‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hd]
  refine (norm_setIntegral_le_of_norm_le_const (C := (K : ℝ) * dist p q)
    (isCompact_closedBall p 4).measure_lt_top ?_).trans ?_
  · intro w _
    dsimp only [d]
    rw [← sub_mul, norm_mul]
    have h1 := mul_le_mul_of_nonneg_left (hb w) (norm_nonneg (kernel p w - kernel q w))
    rw [mul_one, Real.norm_eq_abs] at h1
    rw [Real.norm_eq_abs (kernel p w - kernel q w)]
    exact h1.trans (hK p q w)
  · rw [ball_volume, mul_right_comm]

theorem radialOutput_uniform :
    ∃ M : NNReal, ∀ (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] (f : OrbitSurface Δ → ℝ),
      Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) → LipschitzWith M (radialOutput Δ f) := by
  obtain ⟨K, hK⟩ := kernel_lipschitz
  let C := (K : ℝ) * (volume : Measure ℍ).real (closedBall UpperHalfPlane.I 4)
  let M : NNReal := ⟨max 1 C, zero_le_one.trans (le_max_left _ _)⟩
  refine ⟨M, ?_⟩
  intro Δ _ f hm hf
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change _ ≤ max 1 C * dist x y
  by_cases h : dist x y ≤ 1
  · obtain ⟨p, rfl⟩ := OrbitSurface.projection_surjective Δ x
    obtain ⟨q, rfl⟩ := OrbitSurface.projection_surjective Δ y
    obtain ⟨g, hg⟩ := OrbitSurface.exists_dist_projection_eq Δ p q
    rw [hg] at h ⊢
    rw [← OrbitSurface.projection_smul Δ g q, radialOutput_lift Δ f hm hf,
      radialOutput_lift Δ f hm hf]
    exact (average_bound K hK _ (hm.comp (OrbitSurface.measurable_projection Δ))
      (fun z => hf _) _ _ h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · obtain ⟨a, b⟩ := radialOutput_range Δ f hf x
    obtain ⟨c, d⟩ := radialOutput_range Δ f hf y
    rw [Real.dist_eq]
    apply le_trans (b := 1)
    · exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_of_not_ge h)

theorem radialOutput_preserves_mass [IsCancelSMul Γ ℍ] (f : OrbitSurface Γ → ℝ)
    (hm : Measurable f) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    (∫⁻ q, ENNReal.ofReal (radialOutput Γ f q) ∂OrbitSurface.area Γ) =
      ∫⁻ q, ENNReal.ofReal (f q) ∂OrbitSurface.area Γ := by
  obtain ⟨M, hM⟩ := radialOutput_uniform
  exact old_quotient_heat_output_preserves_mass Γ radialLaw radialLaw_prob radialLaw_transport
    radialDensity radialDensity_measurable (fun _ => rfl) radialDensity_symm
    (fun g p q => congrArg ENNReal.ofReal (kernel_invariant g.val p q)) f hm hf
    (hM Γ f hm hf).continuous.measurable

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets

theorem radialOutput_chart (f : OrbitSurface Γ → ℝ) (hm : Continuous f)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ 1 (originalRealLift Γ (radialOutput Γ f)) upperPlane := by
  let π := OrbitSurface.projection Γ
  have hπ : LipschitzWith 1 π := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [NNReal.coe_one, one_mul] using OrbitSurface.dist_projection_le Γ x y
  let e := Complex.equivRealProdCLM.symm
  have he : MapsTo e upperPlane upper := by
    intro x hx
    exact hx
  have h := (complexAverage_smooth (hm.comp hπ.continuous)).comp
    (e.contDiff.contDiffOn) he
  apply (h.of_le (by simp : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))).congr
  intro p hp
  change 0 < p.2 at hp
  rw [originalRealLift, dite_eq_left hp, radialOutput_lift Γ f hm.measurable hf]
  exact (complexAverage_coe (f ∘ π) ⟨⟨p.1, p.2⟩, hp⟩).symm

/-- The same physical cutoff has a uniform Lipschitz bound and support budget.
The last comparison isolates the remaining energy estimate for radial averaging. -/
theorem radial_clamp_estimates (α : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 2) :
    ∃ M : NNReal, ∀ (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
      (f : OrbitSurface Δ → ℝ) (S : Set (OrbitSurface Δ)),
      Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      (∀ q ∈ S, ∀ y ∈ ball q 3, f y = 1) →
      let u := radialOutput Δ f
      let φ := smoothingClamp α ∘ u
      LipschitzWith M φ ∧ (∀ q, φ q ∈ Icc (0 : ℝ) 1) ∧ (∀ q ∈ S, φ q = 1) ∧
      OrbitSurface.area Δ {q | φ q ≠ 0} ≤
        (ENNReal.ofReal α)⁻¹ * (∫⁻ q, ENNReal.ofReal (f q) ∂OrbitSurface.area Δ) ∧
      weakEnergy Δ (fun q => (φ q : ℂ)) ≤
        ENNReal.ofReal ((1 - 2 * α)⁻¹ ^ 2) * weakEnergy Δ (fun q => (u q : ℂ)) := by
  obtain ⟨M, hM⟩ := radialOutput_uniform
  refine ⟨smoothingClampLip α hα * M, ?_⟩
  intro Δ _ _ f S hm hf hs
  have hL := hM Δ f hm.measurable hf
  obtain ⟨a, b, c⟩ := smoothed_cutoff_plateau α hα hL S (fun q hq => by
    rw [radialOutput_plateau Δ f hm.measurable hf q (hs q hq)]
    exact sub_le_self _ hα₀.le)
  refine ⟨a, b, c, ?_, smoothed_original_cutoff_form_energy Δ α hα₀ hα _
    (radialOutput_chart Δ f hm hf)⟩
  rw [← radialOutput_preserves_mass Δ f hm.measurable hf]
  exact smoothed_cutoff_support_area _ α hα₀ hα hL.continuous.measurable

end WP.Geometry.HyperbolicModel.CutoffSmoothing
