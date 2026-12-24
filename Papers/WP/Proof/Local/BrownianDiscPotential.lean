import Papers.WP.Proof.Local.ConformalWitness.NativeBrownianCriterion
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DiscGreenField

/-! A bounded strictly subharmonic function for the actual Brownian
generator. The filled disk coordinate gives a global potential even
when the original surface has infinitely many deleted cusp points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric InnerProductSpace IsManifold MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Geometry.ConformalNormal (euclideanLaplacian)
open WP.V5.Spectral.FilledCurvature (euclideanLaplacian_comp_analytic)

theorem brownian_laplacian_germ (f g : ℂ → ℝ) (z : ℂ) (h : f =ᶠ[𝓝 z] g) :
    euclideanLaplacian f z = euclideanLaplacian g z := by
  have he (a : ℂ) : (fun w => fderiv ℝ f w a) =ᶠ[𝓝 z] (fun w => fderiv ℝ g w a) :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ h' => congrArg (fun l => l a) h'
  unfold euclideanLaplacian
  rw [(he 1).fderiv_eq, (he Complex.I).fderiv_eq]

private lemma laplacian_square_real_part (z : ℂ) :
    euclideanLaplacian (fun w : ℂ => w.re ^ 2) z = 2 := by
  have hf (w : ℂ) : fderiv ℝ (fun a : ℂ => a.re ^ 2) w =
      (2 * w.re) • Complex.reCLM := by
    simpa only [Complex.reCLM_apply, Nat.reduceSub, pow_one, two_smul, two_mul] using
      ((Complex.reCLM.hasFDerivAt (x := w)).pow 2).fderiv
  unfold euclideanLaplacian
  simp only [hf, smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.one_re,
    Complex.I_re, mul_one, mul_zero]
  have hh := ((Complex.reCLM.hasFDerivAt (x := z)).const_mul 2).fderiv
  simp only [Complex.reCLM_apply] at hh
  rw [hh]
  simp

set_option maxHeartbeats 650000 in
-- The chart and derivative calculations use two different manifold structures.
theorem brownian_disc_potential
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hDisk : Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ WP.V5.Local.unitDisc)) :
    ∃ h : OrbitSurface Γ → ℝ, Continuous h ∧ (∀ q, h q ∈ Icc (0 : ℝ) 1) ∧
      ∃ hh : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ h) (z : ℂ),
        ∀ q, 0 < nativeBrownianGenerator Γ h hh q := by
  obtain ⟨e⟩ := hDisk
  let π := OrbitSurface.projection Γ
  let F (q : OrbitSurface Γ) : ℂ := (e (oldPoint Γ q)).val
  let f : ℂ → ℂ := F ∘ π ∘ UpperHalfPlane.ofComplex
  have hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ F :=
    contMDiff_subtype_val.comp (e.contMDiff.comp ((oldPoint_analytic Γ).of_le (by simp)))
  have hf (w : ℍ) : DifferentiableAt ℂ f (w : ℂ) := by
    have h := ((hF.comp ((OrbitSurface.analytic_projection Γ).of_le (by simp)))
      (UpperHalfPlane.ofComplex (w : ℂ))).comp
      (w : ℂ) (UpperHalfPlane.contMDiffAt_ofComplex w.im_pos)
    exact h.contDiffAt.differentiableAt (by simp)
  have hfEq (w : ℍ) : f (w : ℂ) = F (π w) := by
    unfold f
    rw [Function.comp_apply, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos w.im_pos]
  let Y := fun w : ℂ => w.re ^ 2
  let h := Y ∘ F
  have hY : ContDiff ℝ 2 Y := Complex.reCLM.contDiff.pow 2
  have hAf (w : ℍ) : AnalyticAt ℂ f (w : ℂ) := by
    have hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im} := fun z hz =>
      (hf ⟨z, hz⟩).differentiableWithinAt
    have hOpen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    exact hd.analyticAt (hOpen.mem_nhds w.im_pos)
  have hGerm (w : ℍ) : realComplexLift Γ h =ᶠ[𝓝 (w : ℂ)] Y ∘ f := by
    rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq w, eventually_map]
    exact Eventually.of_forall fun z => by
      rw [realComplexLift_projection, Function.comp_apply, hfEq]
      rfl
  have hh (w : ℍ) : ContDiffAt ℝ 2 (realComplexLift Γ h) (w : ℂ) :=
    (hY.contDiffAt.comp _ ((hAf w).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
      (hGerm w)
  refine ⟨h, hY.continuous.comp hF.continuous, ?_, hh, ?_⟩
  · intro q
    have hN : ‖F q‖ < 1 := by
      have hp := (e (oldPoint Γ q)).property
      change dist (F q) (0 : ℂ) < 1 at hp
      simpa only [dist_zero_right] using hp
    exact ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr
      ((Complex.abs_re_le_norm _).trans hN.le)⟩
  · intro o
    let a := OrbitSurface.representative Γ o
    have ha : π a = o := OrbitSurface.representative_rightInverse Γ o
    let H := oldFilledChart Γ o
    let p := e (oldPoint Γ o)
    let D := chartAt ℂ p
    let g : ℂ → ℂ := H ∘ e.symm ∘ D.symm
    have hDC (p' : WP.V5.Local.unitDisc) : D p' = p'.val := rfl
    have hpD : p ∈ D.source := mem_chart_source ℂ p
    have hDp : D p = F o := hDC p
    have hFoD : F o ∈ D.target := hDp ▸ D.map_source hpD
    have hDinv : D.symm (F o) = p := hDp ▸ D.left_inv hpD
    have hHp : e.symm p ∈ H.source := by
      dsimp [p]
      rw [e.symm_apply_apply]
      exact oldFilledChart_mem_source Γ o
    have hG : DifferentiableAt ℂ g (F o) := by
      have hD' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ D.symm (F o) :=
        contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hFoD
      have hH' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H (e.symm (D.symm (F o))) := by
        rw [hDinv]
        exact contMDiffAt_of_mem_maximalAtlas
          (StructureGroupoid.subset_maximalAtlas _ (Or.inl ⟨o, rfl⟩)) hHp
      have hE' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (e.symm ∘ D.symm) (F o) :=
        (e.symm.contMDiff (D.symm (F o))).comp (F o) hD'
      have hAll : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g (F o) := hH'.comp (F o) hE'
      exact hAll.contDiffAt.differentiableAt (by simp)
    let J := OrbitSurface.localInverse Γ a
    have haT : a ∈ J.target :=
      (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
    have hHval (q : OrbitSurface Γ) : H (oldPoint Γ q) = chartAt ℂ o q :=
      oldFilledChart_oldPoint Γ o q
    have hECont : ContinuousAt (fun w : ℍ => e (oldPoint Γ (π w))) a :=
      e.continuous.continuousAt.comp ((continuous_oldPoint Γ).continuousAt.comp
        (OrbitSurface.continuous_projection Γ).continuousAt)
    have hENear : ∀ᶠ w : ℍ in 𝓝 a, e (oldPoint Γ (π w)) ∈ D.source :=
      hECont.eventually (by
        change D.source ∈ 𝓝 (e (oldPoint Γ (π a)))
        rw [ha]
        exact D.open_source.mem_nhds hpD)
    have hGid : ∀ᶠ w : ℍ in 𝓝 a, g (F (π w)) = (w : ℂ) := by
      filter_upwards [J.open_target.mem_nhds haT, hENear] with w hw hp'
      have hE : D.symm (F (π w)) = e (oldPoint Γ (π w)) := by
        change D.symm (e (oldPoint Γ (π w))).val = _
        rw [← hDC]
        exact D.left_inv hp'
      change H (e.symm (D.symm (F (π w)))) = (w : ℂ)
      rw [hE, e.symm_apply_apply, hHval, OrbitSurface.chartAt_eq_localInverse]
      have hJw : J (π w) = w := by
        change J (OrbitSurface.projection Γ w) = w
        rw [← OrbitSurface.localInverse_symm Γ a]
        exact J.right_inv hw
      change chartAt ℂ a (J (π w)) = (w : ℂ)
      rw [hJw]
      rfl
    have hid : g ∘ f =ᶠ[𝓝 (a : ℂ)] id := by
      rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq a, eventually_map]
      filter_upwards [hGid] with w hw
      simpa only [Function.comp_apply, hfEq, id_eq] using hw
    have hd : deriv f (a : ℂ) ≠ 0 := by
      have hdg : DifferentiableAt ℂ g (f (a : ℂ)) := by rwa [hfEq, ha]
      have hid' := hid.deriv_eq
      rw [deriv_comp _ hdg (hf a), deriv_id] at hid'
      intro hn
      rw [hn, mul_zero] at hid'
      exact zero_ne_one hid'
    rw [← ha, show π a = OrbitSurface.projection Γ a from rfl,
      nativeBrownianGenerator_projection, upstairsBrownianGenerator,
      brownian_laplacian_germ _ _ _ (hGerm a),
      euclideanLaplacian_comp_analytic Y f _ hY.contDiffAt (hAf a)]
    unfold Y
    rw [laplacian_square_real_part]
    have hpa := a.im_pos
    positivity

end WP.V5.Local.ConformalWitness.AnchoredHull
