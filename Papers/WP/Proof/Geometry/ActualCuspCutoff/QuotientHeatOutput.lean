import Papers.WP.Proof.Geometry.ActualCuspCutoff.HeatDisplacement
import Papers.WP.Proof.Geometry.ActualCuspCutoff.OriginalSmoothingAssembly

/-! A single upstairs time-one heat law gives the actual quotient
transition and the literal averaged value used in the N.3 cutoff. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.PlanarCutoffs

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Push the one prescribed upstairs law from any lift of the actual old
point. Its independence of the representative follows from equivariance. -/
def oldQuotientHeatKernel (Γ : Subgroup SL(2,ℝ)) (κ : ℍ → Measure ℍ) (q : OrbitSurface Γ) :
    Measure (OrbitSurface Γ) :=
  Measure.map (OrbitSurface.projection Γ) (κ ((OrbitSurface.projection_surjective Γ q).choose))

theorem old_quotient_heat_kernel_projection (Γ : Subgroup SL(2,ℝ)) (κ : ℍ → Measure ℍ)
    (hIso : ∀ (A : SL(2,ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p))
    (p : ℍ) : oldQuotientHeatKernel Γ κ (OrbitSurface.projection Γ p) =
      Measure.map (OrbitSurface.projection Γ) (κ p) := by
  let q := OrbitSurface.projection Γ p
  let z := (OrbitSurface.projection_surjective Γ q).choose
  have hz : OrbitSurface.projection Γ z = OrbitSurface.projection Γ p :=
    (OrbitSurface.projection_surjective Γ q).choose_spec
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ p z).mp hz.symm
  change Measure.map (OrbitSurface.projection Γ) (κ z) = _
  rw [←hγ,show κ (γ • p) = Measure.map (fun y => γ • y) (κ p) from hIso γ p,
    Measure.map_map (OrbitSurface.measurable_projection Γ)
      (OrbitSurface.isometry_action Γ γ).continuous.measurable]
  congr 1
  funext y
  exact OrbitSurface.projection_smul Γ γ y

/-- A genuine invariant probability law upstairs yields a probability
transition and the same quantitative uniform displacement statement
at every quotient point. -/
theorem old_quotient_heat_kernel_uniform (κ : ℍ → Measure ℍ)
    (hProb : IsProbabilityMeasure (κ UpperHalfPlane.I))
    (hIso : ∀ (A : SL(2,ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p))
    (α : ℝ) (hα : 0 < α) :
    ∃ R : ℝ, 0 < R ∧ ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] (q : OrbitSurface Γ),
      IsProbabilityMeasure (oldQuotientHeatKernel Γ κ q) ∧
        oldQuotientHeatKernel Γ κ q ((ball q R)ᶜ) < ENNReal.ofReal α := by
  obtain ⟨R,hR,hTail⟩ := uniform_quotient_heat_displacement κ hProb hIso α hα
  refine ⟨R,hR,?_⟩
  intro Γ hΓ q
  obtain ⟨p,rfl⟩ := OrbitSurface.projection_surjective Γ q
  rw [old_quotient_heat_kernel_projection Γ κ hIso p]
  refine ⟨?_,hTail Γ p⟩
  obtain ⟨A,rfl⟩ := MulAction.exists_smul_eq SL(2,ℝ) UpperHalfPlane.I p
  rw [hIso,Measure.map_map (OrbitSurface.measurable_projection Γ)
    (isometry_smul ℍ A).continuous.measurable]
  let := hProb
  exact (Measure.isProbabilityMeasure_map_iff
    ((OrbitSurface.measurable_projection Γ).comp (isometry_smul ℍ A).continuous.measurable).aemeasurable).mpr hProb

/-- The literal real Markov average of a unit-range initial function on
the same old surface. -/
def oldQuotientHeatOutput (Γ : Subgroup SL(2,ℝ)) (κ : ℍ → Measure ℍ)
    (f : OrbitSurface Γ → ℝ) (q : OrbitSurface Γ) : ℝ :=
  (∫⁻ y, ENNReal.ofReal (f y) ∂oldQuotientHeatKernel Γ κ q).toReal

theorem old_quotient_heat_output_eq (Γ : Subgroup SL(2,ℝ)) (κ : ℍ → Measure ℍ)
    (f : OrbitSurface Γ → ℝ) (hRange : ∀ q, f q ∈ Icc (0:ℝ) 1)
    (q : OrbitSurface Γ) (hProb : IsProbabilityMeasure (oldQuotientHeatKernel Γ κ q)) :
    ENNReal.ofReal (oldQuotientHeatOutput Γ κ f q) =
      ∫⁻ y, ENNReal.ofReal (f y) ∂oldQuotientHeatKernel Γ κ q := by
  let := hProb
  have hLe : (∫⁻ y, ENNReal.ofReal (f y) ∂oldQuotientHeatKernel Γ κ q) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _y, (1:ℝ≥0∞) ∂oldQuotientHeatKernel Γ κ q := by
        apply lintegral_mono
        intro y
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hRange y).2
      _ = 1 := by rw [lintegral_const,measure_univ,mul_one]
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hLe)


/-- The second moment in the curvature variance argument is the same
pointwise heat average of the square and is at most one. -/
theorem old_quotient_heat_output_range (Γ : Subgroup SL(2,ℝ)) (κ : ℍ → Measure ℍ)
    (f : OrbitSurface Γ → ℝ) (hRange : ∀ q, f q ∈ Icc (0:ℝ) 1)
    (q : OrbitSurface Γ) (hProb : IsProbabilityMeasure (oldQuotientHeatKernel Γ κ q)) :
    oldQuotientHeatOutput Γ κ f q ∈ Icc (0:ℝ) 1 := by
  let := hProb
  have hn : 0 ≤ oldQuotientHeatOutput Γ κ f q := ENNReal.toReal_nonneg
  have hI : ENNReal.ofReal (oldQuotientHeatOutput Γ κ f q) ≤ 1 := by
    rw [old_quotient_heat_output_eq Γ κ f hRange q hProb]
    calc
      _ ≤ ∫⁻ _y, (1:ℝ≥0∞) ∂oldQuotientHeatKernel Γ κ q :=
        lintegral_mono fun y => by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hRange y).2
      _ = 1 := by rw [lintegral_const,measure_univ,mul_one]
  exact ⟨hn, (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by
    simpa only [ENNReal.ofReal_one] using hI)⟩

/-- Mass preservation on the actual original quotient. Symmetric
upstairs density and equivariance give a symmetric periodized density.
This uses the same Borel fundamental domain that defines old area. -/
theorem old_quotient_heat_output_preserves_mass (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (κ : ℍ → Measure ℍ)
    (hProb : ∀ p, IsProbabilityMeasure (κ p))
    (hIso : ∀ (A : SL(2,ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p))
    (k : ℍ → ℍ → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (hDensity : ∀ p, κ p = volume.withDensity (k p))
    (hSym : ∀ p q, k p q = k q p) (hDeck : ∀ (g : Γ) p q, k (g • p) (g • q) = k p q)
    (f : OrbitSurface Γ → ℝ) (hf : Measurable f) (hF : ∀ q, f q ∈ Icc (0:ℝ) 1)
    (hOut : Measurable (oldQuotientHeatOutput Γ κ f)) :
    (∫⁻ q, ENNReal.ofReal (oldQuotientHeatOutput Γ κ f q) ∂OrbitSurface.area Γ) =
      ∫⁻ q, ENNReal.ofReal (f q) ∂OrbitSurface.area Γ := by
  let π := OrbitSurface.projection Γ
  let μ := (volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ)
  let g := fun p => ENNReal.ofReal (f (π p))
  let J (p q : ℍ) := ∑' γ : Γ, k p (γ • q)
  have hπ : Measurable π := OrbitSurface.measurable_projection Γ
  have hμ : OrbitSurface.area Γ = Measure.map π μ := rfl
  have hG : Measurable g := (hf.comp hπ).ennreal_ofReal
  have hk' (p : ℍ) : Measurable (k p) := hk.comp (measurable_const.prodMk measurable_id)
  have hJ : Measurable (Function.uncurry J) := Measurable.tsum fun γ =>
    hk.comp (measurable_fst.prodMk ((measurable_const_smul γ).comp measurable_snd))
  have hSym' (p q : ℍ) : J p q = J q p := by
    change (∑' γ : Γ, k p (γ • q)) = ∑' γ : Γ, k q (γ • p)
    calc
      _ = ∑' γ : Γ, k q (γ⁻¹ • p) := by
        congr 1
        funext γ
        rw [hSym p (γ • q),←hDeck γ q (γ⁻¹ • p),smul_inv_smul]
      _ = _ := (Equiv.inv Γ).tsum_eq (fun γ : Γ => k q (γ • p))
  have hNorm (p : ℍ) : (∫⁻ q, J p q ∂μ) = 1 := by
    have h := (OrbitSurface.isFundamentalDomain Γ).lintegral_eq_tsum'' (k p)
    have hTerm (γ : Γ) : AEMeasurable (fun q : ℍ => k p (γ • q)) μ :=
      ((hk' p).comp (measurable_const_smul γ)).aemeasurable
    have hSum := lintegral_tsum hTerm
    change (∫⁻ q, k p q) = (∑' γ : Γ, ∫⁻ q, k p (γ • q) ∂μ) at h
    rw [←hSum] at h
    change (∫⁻ q, k p q) = (∫⁻ q, J p q ∂μ) at h
    let := hProb p
    have hK : (κ p) univ = ∫⁻ q, k p q := by
      rw [hDensity p,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    rw [←h,←hK,measure_univ]
  have hRead (p : ℍ) : ENNReal.ofReal (oldQuotientHeatOutput Γ κ f (π p)) =
      ∫⁻ q, J p q * g q ∂μ := by
    have hProb' : IsProbabilityMeasure (oldQuotientHeatKernel Γ κ (π p)) := by
      rw [old_quotient_heat_kernel_projection Γ κ hIso p]
      exact (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr (hProb p)
    rw [old_quotient_heat_output_eq Γ κ f hF (π p) hProb',
      old_quotient_heat_kernel_projection Γ κ hIso p,
      lintegral_map hf.ennreal_ofReal hπ, hDensity p,
      lintegral_withDensity_eq_lintegral_mul _ (hk' p) hG]
    have h := (OrbitSurface.isFundamentalDomain Γ).lintegral_eq_tsum'' (fun q => k p q * g q)
    have hTerm (γ : Γ) : AEMeasurable (fun q : ℍ => k p (γ • q) * g (γ • q)) μ :=
      (((hk' p).mul hG).comp (measurable_const_smul γ)).aemeasurable
    have hSum := lintegral_tsum hTerm
    change (∫⁻ q, k p q * g q) = (∑' γ : Γ, ∫⁻ q, k p (γ • q) * g (γ • q) ∂μ) at h
    rw [←hSum] at h
    refine h.trans (lintegral_congr fun q => ?_)
    simp only [g,π,OrbitSurface.projection_smul,ENNReal.tsum_mul_right,J]
  rw [hμ,lintegral_map hOut.ennreal_ofReal hπ,lintegral_map hf.ennreal_ofReal hπ]
  change (∫⁻ p, ENNReal.ofReal (oldQuotientHeatOutput Γ κ f (π p)) ∂μ) = ∫⁻ q, g q ∂μ
  simp_rw [hRead]
  rw [lintegral_lintegral_swap ((hJ.mul (hG.comp measurable_snd)).aemeasurable)]
  apply lintegral_congr
  intro q
  calc
    _ = (∫⁻ p, J q p * g q ∂μ) := lintegral_congr fun p => by rw [hSym' p q]
    _ = (∫⁻ p, J q p ∂μ) * g q :=
      lintegral_mul_const _ (hJ.comp (measurable_const.prodMk measurable_id))
    _ = _ := by rw [hNorm,one_mul]

/-- Use one fixed upstairs transition for every original complete surface.
The named heat output is the literal quotient expectation. Displacement,
the uniform Lipschitz constant from the variance identity and the final
cutoff are derived without choosing any other transition or output. -/
theorem old_quotient_heat_output_literal_cutoff
    (κ : ℍ → Measure ℍ) (hProb : IsProbabilityMeasure (κ UpperHalfPlane.I))
    (hIso : ∀ (A : SL(2,ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p))
    (k : ℍ → ℍ → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (hDensity : ∀ p, κ p = volume.withDensity (k p))
    (hSym : ∀ p q, k p q = k q p)
    (hInvariant : ∀ (A : SL(2,ℝ)) p q, k (A • p) (A • q) = k p q)
    (α : ℝ) (hα₀ : 0 < α) (hα : α < 1/2) :
    ∃ R : ℝ, 0 < R ∧ ∃ M : NNReal, ∀ (Γ : Subgroup SL(2,ℝ))
      [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (S : Set (OrbitSurface Γ))
      (f : OrbitSurface Γ → ℝ), Measurable f → (∀ q, f q ∈ Icc (0:ℝ) 1) →
      (∀ q ∈ S, ∀ y ∈ ball q R, f y = 1) →
      let u := oldQuotientHeatOutput Γ κ f
      ContDiffOn ℝ 1 (originalRealLift Γ u) upperPlane →
      (∀ z : ℍ, ∃ D : ℝ → ℝ, IntervalIntegrable D volume 0 1 ∧
        oldQuotientHeatOutput Γ κ (fun q => (f q)^2) (OrbitSurface.projection Γ z) -
            (u (OrbitSurface.projection Γ z))^2 = 2 * ∫ t in (0:ℝ)..1, D t ∧
        ∀ t ∈ Icc (0:ℝ) 1, originalGradientNormSq Γ u z ≤ Real.exp (2*t)*D t) →
      weakEnergy Γ (fun q => (u q : ℂ)) ≤ weakEnergy Γ (fun q => (f q : ℂ)) →
      let φ := smoothingClamp α ∘ u
      LipschitzWith M φ ∧
        (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧ (∀ q ∈ S, φ q = 1) ∧
        weakEnergy Γ (fun q => (φ q : ℂ)) ≤
          ENNReal.ofReal ((1-2*α)⁻¹^2) * weakEnergy Γ (fun q => (f q : ℂ)) ∧
        OrbitSurface.area Γ {q | φ q ≠ 0} ≤
          (ENNReal.ofReal α)⁻¹ * OrbitSurface.area Γ {q | f q ≠ 0} := by
  obtain ⟨R,hR,hKernel⟩ := old_quotient_heat_kernel_uniform κ hProb hIso α hα₀
  let γ := (1-Real.exp (-2))⁻¹
  have hγ : 0 ≤ γ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  let K : NNReal := (Real.sqrt γ).toNNReal
  have hK : (K:ℝ)^2 = γ := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _),Real.sq_sqrt hγ]
  refine ⟨R,hR,smoothingClampLip α hα*K,?_⟩
  intro Γ hΓ hΓ' S f hf hF hPlateau
  dsimp only
  intro hU hVariance hEnergy
  let u := oldQuotientHeatOutput Γ κ f
  have hSecond (q : OrbitSurface Γ) :
      oldQuotientHeatOutput Γ κ (fun p => (f p)^2) q ≤ 1 :=
    (old_quotient_heat_output_range Γ κ (fun p => (f p)^2)
      (fun p => ⟨sq_nonneg _, (pow_le_one₀ (hF p).1 (hF p).2)⟩) q (hKernel Γ q).1).2
  have hGrad (z : ℍ) : originalGradientNormSq Γ u z ≤ (K:ℝ)^2 := by
    obtain ⟨D,hD,hV,hCurv⟩ := hVariance z
    rw [hK]
    simpa only [mul_one,γ,u] using heat_gradient_bound_from_variance (by norm_num : (0:ℝ) < 1)
      (hSecond _) D hD hV hCurv
  have hProbAll (p : ℍ) : IsProbabilityMeasure (κ p) := by
    obtain ⟨A,rfl⟩ := MulAction.exists_smul_eq SL(2,ℝ) UpperHalfPlane.I p
    rw [hIso]
    exact (Measure.isProbabilityMeasure_map_iff (isometry_smul ℍ A).continuous.measurable.aemeasurable).mpr hProb
  have hMass := old_quotient_heat_output_preserves_mass Γ κ hProbAll hIso k hk hDensity hSym
    (fun g p q => hInvariant g p q) f hf hF
    (original_lipschitz_of_gradient_bound Γ u hU K hGrad).continuous.measurable
  exact actual_smoothed_cutoff_bounds Γ α hα₀ hα R S f u hf hF hPlateau hU K hGrad
    (oldQuotientHeatKernel Γ κ) (fun q => (hKernel Γ q).1)
    (fun q => old_quotient_heat_output_eq Γ κ f hF q (hKernel Γ q).1)
    (fun q _ => (hKernel Γ q).2.le) hMass hEnergy

/-- Existential form of the literal original heat cutoff. -/
theorem old_quotient_heat_output_smoothed_cutoff
    (κ : ℍ → Measure ℍ) (hProb : IsProbabilityMeasure (κ UpperHalfPlane.I))
    (hIso : ∀ (A : SL(2,ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p))
    (k : ℍ → ℍ → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (hDensity : ∀ p, κ p = volume.withDensity (k p))
    (hSym : ∀ p q, k p q = k q p)
    (hInvariant : ∀ (A : SL(2,ℝ)) p q, k (A • p) (A • q) = k p q)
    (α : ℝ) (hα₀ : 0 < α) (hα : α < 1/2) :
    ∃ R : ℝ, 0 < R ∧ ∃ M : NNReal, ∀ (Γ : Subgroup SL(2,ℝ))
      [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (S : Set (OrbitSurface Γ))
      (f : OrbitSurface Γ → ℝ), Measurable f → (∀ q, f q ∈ Icc (0:ℝ) 1) →
      (∀ q ∈ S, ∀ y ∈ ball q R, f y = 1) →
      let u := oldQuotientHeatOutput Γ κ f
      ContDiffOn ℝ 1 (originalRealLift Γ u) upperPlane →
      (∀ z : ℍ, ∃ D : ℝ → ℝ, IntervalIntegrable D volume 0 1 ∧
        oldQuotientHeatOutput Γ κ (fun q => (f q)^2) (OrbitSurface.projection Γ z) -
            (u (OrbitSurface.projection Γ z))^2 = 2 * ∫ t in (0:ℝ)..1, D t ∧
        ∀ t ∈ Icc (0:ℝ) 1, originalGradientNormSq Γ u z ≤ Real.exp (2*t)*D t) →
      weakEnergy Γ (fun q => (u q : ℂ)) ≤ weakEnergy Γ (fun q => (f q : ℂ)) →
      ∃ φ : OrbitSurface Γ → ℝ, LipschitzWith M φ ∧
        (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧ (∀ q ∈ S, φ q = 1) ∧
        weakEnergy Γ (fun q => (φ q : ℂ)) ≤
          ENNReal.ofReal ((1-2*α)⁻¹^2) * weakEnergy Γ (fun q => (f q : ℂ)) ∧
        OrbitSurface.area Γ {q | φ q ≠ 0} ≤
          (ENNReal.ofReal α)⁻¹ * OrbitSurface.area Γ {q | f q ≠ 0} := by
  obtain ⟨R,hR,M,hM⟩ := old_quotient_heat_output_literal_cutoff κ hProb hIso k hk hDensity hSym
    hInvariant α hα₀ hα
  refine ⟨R,hR,M,?_⟩
  intro Γ _ _ S f hf hF hPlateau
  dsimp only
  intro hU hVariance hEnergy
  exact ⟨smoothingClamp α ∘ oldQuotientHeatOutput Γ κ f,
    hM Γ S f hf hF hPlateau hU hVariance hEnergy⟩

end WP.V5.Spectral.PlanarCutoffs
