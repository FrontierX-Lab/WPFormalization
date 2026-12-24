import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCompactGreen
import Papers.WP.Proof.Spectral.V5ActualLaplacian

/-! The original compact graph controls its genuine conformal gradient density. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set InnerProductSpace
open scoped ContDiff UpperHalfPlane MatrixGroups Topology ComplexConjugate ENNReal

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightCocycle

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The real part of the invariant local pairing is the actual weighted
square sum of the two Euclidean derivatives. -/
theorem hyperbolicGradientPair_self_re (F : ℂ → ℂ) (z : ℍ) :
    (hyperbolicGradientPair F F z).re = z.im ^ 2 *
      (‖fderiv ℝ F (z : ℂ) 1‖ ^ 2 + ‖fderiv ℝ F (z : ℂ) Complex.I‖ ^ 2) := by
  simp only [hyperbolicGradientPair, gradientPair, Complex.mul_re, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    zero_mul, sub_zero, Complex.sq_norm, Complex.normSq_apply]
  ring

omit [DiscreteTopology ↥Γ] [IsCancelSMul ↥Γ ℍ] in
private theorem zeroExtendedLift_deck_germ (u : ActualPDE.Surface Γ → ℂ) (z : ℍ) (γ : Γ) :
    ActualPDE.zeroExtendedLift Γ u ∘ mobiusComplex (γ : SL(2, ℝ)) =ᶠ[𝓝 (z : ℂ)]
      ActualPDE.zeroExtendedLift Γ u := by
  have hOpen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hOpen.mem_nhds (show (z : ℂ) ∈ {w : ℂ | 0 < w.im} from z.im_pos)]
    with w hw
  let a : ℍ := ⟨w, hw⟩
  change ActualPDE.zeroExtendedLift Γ u (mobiusComplex (γ : SL(2, ℝ)) (a : ℂ)) =
    ActualPDE.zeroExtendedLift Γ u (a : ℂ)
  have he : mobiusComplex (γ : SL(2, ℝ)) (a : ℂ) = ((γ • a : ℍ) : ℂ) := by
    rw [mobiusComplex, UpperHalfPlane.ofComplex_apply]
    rfl
  rw [he]
  change ActualPDE.zeroExtendedLift Γ u ((γ • a : ℍ) : ℂ) =
    ActualPDE.zeroExtendedLift Γ u (a : ℂ)
  have hp : OrbitSurface.projection Γ (γ • a) = OrbitSurface.projection Γ a :=
    (OrbitSurface.projection_eq_iff Γ _ _).2 ⟨γ⁻¹, inv_smul_smul γ a⟩
  unfold ActualPDE.zeroExtendedLift
  rw [dite_eq_left (show 0 < ((γ • a : ℍ) : ℂ).im from (γ • a : ℍ).im_pos),
    dite_eq_left (show 0 < (a : ℂ).im from a.im_pos)]
  exact congrArg u hp

private theorem hyperbolicGradientPair_self_deck
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (z : ℍ) (γ : Γ) :
    hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ u) (ActualPDE.zeroExtendedLift Γ u)
      (γ • z) =
    hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ u) (ActualPDE.zeroExtendedLift Γ u) z := by
  let F := ActualPDE.zeroExtendedLift Γ u
  have hOpen : IsOpen ActualPDE.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  have hz : ((γ • z : ℍ) : ℂ) ∈ ActualPDE.upperHalfPlaneSet := (γ • z : ℍ).im_pos
  have hDiff : DifferentiableAt ℝ F ((γ • z : ℍ) : ℂ) :=
    (hu.1.differentiableOn (by simp) _ hz).differentiableAt (hOpen.mem_nhds hz)
  change hyperbolicGradientPair F F ((γ : SL(2, ℝ)) • z) = hyperbolicGradientPair F F z
  rw [← hyperbolicGradientPair_smul (γ : SL(2, ℝ)) z hDiff hDiff]
  unfold hyperbolicGradientPair
  rw [(zeroExtendedLift_deck_germ Γ u z γ).fderiv_eq]

set_option maxHeartbeats 1600000 in
-- The quotient representative is checked through deck invariance and the two integrals.
/-- Actual compact smooth core pairs have a continuous descended energy
density. Its integral is the true graph pairing, hence is bounded by the
product of the actual graph-coordinate norms. -/
theorem exists_compactCore_energy_density
    (p : H Γ × H Γ) {u v : ActualPDE.Surface Γ → ℂ}
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (huC : HasCompactSupport u)
    (hEq : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = v (OrbitSurface.projection Γ z))
    (huP : hu.2.toLp u = p.1) (hvP : hv.toLp v = p.2) :
    ∃ e : ActualPDE.Surface Γ → ℝ, Continuous e ∧ HasCompactSupport e ∧
      (∀ q, 0 ≤ e q) ∧
      (∀ z : ℍ, e (OrbitSurface.projection Γ z) =
        z.im ^ 2 * (‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1‖ ^ 2 +
          ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I‖ ^ 2)) ∧
      (∫ q, e q ∂ActualPDE.surfaceArea Γ) ≤ ‖p.1‖ * ‖p.2‖ := by
  classical
  let π := OrbitSurface.projection Γ
  let F := ActualPDE.zeroExtendedLift Γ u
  let E (z : ℍ) := hyperbolicGradientPair F F z
  let chooseRep (q : ActualPDE.Surface Γ) : ℍ := (OrbitSurface.projection_surjective Γ q).choose
  have hRep (q : ActualPDE.Surface Γ) : π (chooseRep q) = q :=
    (OrbitSurface.projection_surjective Γ q).choose_spec
  let G (q : ActualPDE.Surface Γ) := E (chooseRep q)
  have hGE (z : ℍ) : G (π z) = E z := by
    obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z (chooseRep (π z))).mp (hRep _).symm
    change E (chooseRep (π z)) = E z
    rw [← hγ]
    exact hyperbolicGradientPair_self_deck Γ u hu z γ
  have hUp : IsOpen ActualPDE.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
  have hEC : Continuous E := by
    have hD : Continuous (fun z : ℍ ↦ fderiv ℝ F (z : ℂ)) :=
      (hu.1.fderiv_of_isOpen (m := 0) hUp (by simp)).continuousOn.comp_continuous
        UpperHalfPlane.continuous_coe (fun z ↦ z.im_pos)
    have hE₁ := hD.clm_apply (continuous_const : Continuous (fun _ : ℍ ↦ (1 : ℂ)))
    have hEI := hD.clm_apply (continuous_const : Continuous (fun _ : ℍ ↦ Complex.I))
    have hy : Continuous (fun z : ℍ ↦ ((z.im ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow 2)
    exact hy.mul (((Complex.continuous_conj.comp hE₁).mul hE₁).add
      ((Complex.continuous_conj.comp hEI).mul hEI))
  have hGC : Continuous G :=
    (OrbitSurface.continuous_iff Γ G).mpr (hEC.congr (fun z ↦ (hGE z).symm))
  have hGZero (q : ActualPDE.Surface Γ) (hq : q ∉ tsupport u) : G q = 0 := by
    let z := chooseRep q
    have hz : π z = q := hRep q
    have hzN : z ∈ π ⁻¹' (tsupport u)ᶜ := by
      change π z ∉ tsupport u
      rwa [hz]
    have hO := (isClosed_tsupport u).isOpen_compl.preimage (OrbitSurface.continuous_projection Γ)
    have hImage := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hO
    have hLoc : F =ᶠ[𝓝 (z : ℂ)] 0 := by
      filter_upwards [hImage.mem_nhds (mem_image_of_mem UpperHalfPlane.coe hzN)] with w hw
      obtain ⟨a, ha, rfl⟩ := hw
      have he : u (π a) = 0 := image_eq_zero_of_notMem_tsupport ha
      exact (dite_eq_left a.im_pos).trans he
    have hFz : fderiv ℝ F (z : ℂ) = 0 := by
      rw [hLoc.fderiv_eq, fderiv_zero]
      rfl
    change E z = 0
    simp [E, hyperbolicGradientPair, gradientPair, hFz]
  have hGS : tsupport G ⊆ tsupport u :=
    closure_minimal (fun q hq ↦ by
      by_contra hn
      exact hq (hGZero q hn)) (isClosed_tsupport u)
  have hGCpt : HasCompactSupport G := huC.of_isClosed_subset (isClosed_tsupport G) hGS
  have hGI : Integrable G (ActualPDE.surfaceArea Γ) := hGC.integrable_of_hasCompactSupport hGCpt
  have hArea : ActualPDE.surfaceArea Γ =
      (volume.restrict (OrbitSurface.fundamentalDomain Γ)).map π :=
    OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)
  have hIntE : IntegrableOn E (OrbitSurface.fundamentalDomain Γ) volume := by
    rw [hArea] at hGI
    exact (hGI.comp_aemeasurable (OrbitSurface.measurable_projection Γ).aemeasurable).congr
      (ae_of_all _ hGE)
  have hIntG : ∫ q, G q ∂ActualPDE.surfaceArea Γ =
      ∫ z in OrbitSurface.fundamentalDomain Γ, E z := by
    rw [hArea, integral_map (OrbitSurface.measurable_projection Γ).aemeasurable
      hGC.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hGE)
  have hPair : (∫ q, conj (u q) * v q ∂ActualPDE.surfaceArea Γ) = ⟪p.1, p.2⟫_ℂ := by
    rw [← huP, ← hvP, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.2.coeFn_toLp, hv.coeFn_toLp] with q hq₁ hq₂
    simp [hq₁, hq₂, RCLike.inner_apply, mul_comm]
  let e : ActualPDE.Surface Γ → ℝ := Complex.reCLM ∘ G
  have hFormula (z : ℍ) : e (π z) = z.im ^ 2 *
      (‖fderiv ℝ F (z : ℂ) 1‖ ^ 2 + ‖fderiv ℝ F (z : ℂ) Complex.I‖ ^ 2) := by
    change (G (π z)).re = _
    rw [hGE]
    exact hyperbolicGradientPair_self_re F z
  refine ⟨e, Complex.reCLM.continuous.comp hGC, hGCpt.comp_left Complex.reCLM.map_zero,
    ?_, hFormula, ?_⟩
  · intro q
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    rw [hFormula]
    positivity
  · have hGreen := quotient_compact_green Γ u u v hu hu huC hv.aestronglyMeasurable hEq
    change (∫ q, Complex.reCLM (G q) ∂ActualPDE.surfaceArea Γ) ≤ _
    have hEqGreen : (∫ q, conj (u q) * v q ∂ActualPDE.surfaceArea Γ) =
        ∫ z in OrbitSurface.fundamentalDomain Γ, E z := hGreen
    rw [Complex.reCLM.integral_comp_comm hGI, hIntG, ← hEqGreen, hPair]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

end WP.V5.Task2.CriticalMoving.ActualOperator
