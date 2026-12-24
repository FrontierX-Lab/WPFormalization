import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCoareaJacobian

/-! Change of variables for the actual area measure on embedded positive-height charts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel

private theorem coe_ofComplex_eq_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    (UpperHalfPlane.ofComplex z : ℂ) = z :=
  congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hz)

private def projectedChart (Γ : Subgroup SL(2, ℝ)) (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    OrbitSurface Γ :=
  OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (g p))

private def chartAreaDensity (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  |((Complex.reCLM.prod Complex.imCLM).comp (fderiv ℝ g p)).det| / (g p).im ^ 2

private theorem actual_chart_area_image
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (g : ℝ × ℝ → ℂ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hDiff : ∀ p ∈ S, DifferentiableAt ℝ g p)
    (hPos : ∀ p ∈ S, 0 < (g p).im)
    (hInj : InjOn (projectedChart Γ g) S) :
    OrbitSurface.area Γ (projectedChart Γ g '' S) =
      ∫⁻ p in S, ENNReal.ofReal (chartAreaDensity g p) := by
  let φ := UpperHalfPlane.ofComplex ∘ g
  let η := Complex.measurableEquivRealProd ∘ g
  let D : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    fun p => (Complex.reCLM.prod Complex.imCLM).comp (fderiv ℝ g p)
  have hφ (p : ℝ × ℝ) (hp : p ∈ S) : ((φ p : ℍ) : ℂ) = g p := coe_ofComplex_eq_of_im_pos (hPos p hp)
  have hΦ : ContinuousOn φ S := fun p hp => ((UpperHalfPlane.contMDiffAt_ofComplex
    (n := (1 : ℕ)) (hPos p hp)).continuousAt.comp (hDiff p hp).continuousAt).continuousWithinAt
  have hI : InjOn φ S := fun x hx y hy he => hInj hx hy (congrArg (OrbitSurface.projection Γ) he)
  have hM : MeasurableSet (φ '' S) := hS.image_of_continuousOn_injOn hΦ hI
  have hP : InjOn (OrbitSurface.projection Γ) (φ '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact congrArg φ (hInj hx hy he)
  have hGi : InjOn g S := fun x hx y hy he => hInj hx hy (congrArg (fun z =>
      OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z)) he)
  have hEi : InjOn η S := fun x hx y hy he => hGi hx hy
    (Complex.measurableEquivRealProd.injective he)
  have hDer (p : ℝ × ℝ) (hp : p ∈ S) : HasFDerivAt η (D p) p := by
    change HasFDerivAt ((Complex.reCLM.prod Complex.imCLM) ∘ g) (D p) p
    exact (Complex.reCLM.prod Complex.imCLM).hasFDerivAt.comp p (hDiff p hp).hasFDerivAt
  have hProj : projectedChart Γ g '' S = OrbitSurface.projection Γ '' (φ '' S) := by
    change (fun p => OrbitSurface.projection Γ (φ p)) '' S = _
    exact (image_image (OrbitSurface.projection Γ) φ S).symm
  have hIm : UpperHalfPlane.coe '' (φ '' S) = Complex.measurableEquivRealProd.symm '' (η '' S) := by
    rw [image_image, image_image]
    apply image_congr
    intro p hp
    change (φ p : ℂ) = Complex.measurableEquivRealProd.symm
      (Complex.measurableEquivRealProd (g p))
    rw [MeasurableEquiv.symm_apply_apply, hφ p hp]
  rw [hProj, OrbitSurface.area_image Γ hM hP, UpperHalfPlane.volume_eq_lintegral, hIm,
    ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
      (fun p hp => (hDer p hp).hasFDerivWithinAt) hEi]
  apply setLIntegral_congr_fun hS
  intro p _
  simp only [Function.comp_apply, η, MeasurableEquiv.symm_apply_apply,
    WP.Geometry.HyperbolicArea.density_eq_ofReal, ← ENNReal.ofReal_mul (abs_nonneg _)]
  unfold chartAreaDensity
  dsimp only [D]
  ring_nf

/-- Exact weighted physical area change of variables for an actual
embedding into the native quotient. -/
theorem actual_quotient_chart_area_lintegral
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (g : ℝ × ℝ → ℂ) (W : Set (ℝ × ℝ)) (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W)
    (hPos : ∀ p ∈ W, 0 < (g p).im)
    (hInj : InjOn (fun p => OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (g p))) W)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hSub : S ⊆ W)
    (G : OrbitSurface Γ → ℝ≥0∞) (hG : Measurable G) :
    let f := fun p => OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (g p))
    (∫⁻ q in f '' S, G q ∂OrbitSurface.area Γ) =
      ∫⁻ p in S, ENNReal.ofReal
          (|((Complex.reCLM.prod Complex.imCLM).comp (fderiv ℝ g p)).det| / (g p).im ^ 2) *
        G (f p) := by
  classical
  let f := projectedChart Γ g
  let ρ := ENNReal.ofReal ∘ chartAreaDensity g
  let P := S.piecewise f (fun _ => OrbitSurface.projection Γ UpperHalfPlane.I)
  have hDiff (p : ℝ × ℝ) (hp : p ∈ W) : DifferentiableAt ℝ g p :=
    (hg.contDiffAt (hW.mem_nhds hp)).differentiableAt (by norm_num)
  have hC : ContinuousOn f W := fun p hp =>
    ((OrbitSurface.continuous_projection Γ).continuousAt.comp
      ((UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) (hPos p hp)).continuousAt.comp
        (hDiff p hp).continuousAt)).continuousWithinAt
  have hP : Measurable P := (hC.mono hSub).measurable_piecewise continuous_const.continuousOn hS
  have hD := hg.continuousOn_fderiv_of_isOpen hW le_rfl
  have hν : ContinuousOn ρ W := ENNReal.continuous_ofReal.comp_continuousOn <|
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℂ (ℝ × ℝ)
        (Complex.reCLM.prod Complex.imCLM)).continuous).comp_continuousOn hD)).abs.div
      ((Complex.continuous_im.comp_continuousOn hg.continuousOn).pow 2)
      fun p hp => pow_ne_zero _ (hPos p hp).ne')
  have hρ : AEMeasurable ρ (volume.restrict S) := (hν.mono hSub).aemeasurable hS
  have hMap : Measure.map P ((volume.restrict S).withDensity ρ) =
      (OrbitSurface.area Γ).restrict (f '' S) := by
    apply Measure.ext
    intro T hT
    rw [Measure.map_apply hP hT, withDensity_apply _ (hP hT), Measure.restrict_restrict (hP hT),
      Measure.restrict_apply hT]
    have hST : MeasurableSet (P ⁻¹' T ∩ S) := (hP hT).inter hS
    have hImg : f '' (P ⁻¹' T ∩ S) = T ∩ f '' S := by
      ext q
      constructor
      · rintro ⟨t, ⟨ht, hs⟩, rfl⟩
        exact ⟨by simpa [P, hs] using ht, ⟨t,hs,rfl⟩⟩
      · rintro ⟨hT, t, hs, rfl⟩
        exact ⟨t, ⟨by simpa [P, hs] using hT, hs⟩, rfl⟩
    have hArea := actual_chart_area_image Γ g _ hST
      (fun p hp => hDiff p (hSub hp.2)) (fun p hp => hPos p (hSub hp.2))
      (hInj.mono (inter_subset_right.trans hSub))
    change OrbitSurface.area Γ (f '' (P ⁻¹' T ∩ S)) = _ at hArea
    rw [hImg] at hArea
    exact hArea.symm
  change (∫⁻ q in f '' S, G q ∂OrbitSurface.area Γ) = ∫⁻ p in S, ρ p * G (f p)
  rw [← hMap, lintegral_map hG hP]
  change (∫⁻ p, (G ∘ P) p ∂(volume.restrict S).withDensity ρ) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hρ (hG.comp hP).aemeasurable]
  apply setLIntegral_congr_fun hS
  intro p hp
  simp [P, hp, Function.comp_def]

end WP.V5.Local.ConformalWitness.AnchoredHull
