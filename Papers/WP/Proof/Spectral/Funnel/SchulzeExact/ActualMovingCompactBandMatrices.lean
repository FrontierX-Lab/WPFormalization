import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactBandGreenReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MovingSupportedBandGreen
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMovingMeasuredPoleCoefficients

/-! The common finite physical band tests the actual reduced resolvent
and the original pole continuously through the moving embedded chart. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped NNReal UpperHalfPlane MatrixGroups ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Spectral.ModelZeta

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

set_option maxHeartbeats 2300000 in
-- The actual original dependent quotient and its measured support are elaborated together.
/-- Measured compact band tests give both genuine weak matrix families
of the original closed operator and its exact residue. -/
theorem continuous_actual_original_compact_band_matrices
    {T X : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (D : Set X) (hD : IsCompact D) (hDM : MeasurableSet D)
    (hFull : ∀ᵐ x ∂μ, x ∈ D) (s : T → ℝ≥0) (hs : Continuous s) (p : T × X → ℍ)
    (hp : ContinuousOn p (univ ×ˢ D)) (hPM : ∀ t, Measurable (fun x => p (t,x)))
    (B C : ∀ t : T, Set (OrbitSurface (sourceGroup (s t))))
    (hB : ∀ t, MeasurableSet (B t)) (hC : ∀ t, IsCompact (C t)) (hBC : ∀ t, B t ⊆ C t)
    (hQ : ∀ t, MeasurePreserving (fun x => OrbitSurface.projection (sourceGroup (s t)) (p (t,x)))
      μ ((OrbitSurface.area (sourceGroup (s t))).restrict (B t)))
    (V : ∀ t, normalSourceHilbert literalNormalSourceFamily (s t) →L[ℂ] Lp ℂ 2 μ)
    (hV : ∀ (t : T) (f : normalSourceHilbert literalNormalSourceFamily (s t)), V t f =ᵐ[μ]
      fun x => f (OrbitSurface.projection (sourceGroup (s t)) (p (t,x))))
    (hOff : ∀ t (f : Lp ℂ 2 μ), ∀ᵐ x ∂OrbitSurface.area (sourceGroup (s t)),
      x ∉ B t → (V t).adjoint f x = 0)
    (hIso : ∀ t, Isometry (V t).adjoint) (f g : Lp ℂ 2 μ) :
    Continuous (fun t : T => inner ℂ ((V t).adjoint f)
      (normalSourcePoleProjection literalNormalSourceFamily (s t) ((V t).adjoint g))) ∧
      Continuous (fun a : T × RightSpectralParameter => inner ℂ ((V a.1).adjoint f)
        (normalSourceReducedResolvent literalNormalSourceFamily (s a.1) a.2.val ((V a.1).adjoint g))) := by
  let F := literalNormalSourceFamily
  let u (t : T) := (V t).adjoint f
  let v (t : T) := (V t).adjoint g
  have hNormU (t : T) : ‖u t‖ = ‖f‖ := by
    simpa only [u,dist_zero_right,map_zero] using (hIso t).dist_eq f 0
  have hNormV (t : T) : ‖v t‖ = ‖g‖ := by
    simpa only [v,dist_zero_right,map_zero] using (hIso t).dist_eq g 0
  have hM (t : T) : ‖u t‖ * ‖v t‖ ≤ ‖f‖ * ‖g‖ := by rw [hNormU,hNormV]
  have hPair : Continuous (fun t => inner ℂ (u t) (v t)) := by
    apply (show Continuous (fun _ : T => inner ℂ f g) from continuous_const).congr
    intro t
    have h := (ContinuousLinearMap.isometry_iff_adjoint_comp_self ((V t).adjoint)).mp (hIso t)
    have h' := congrArg (fun A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => A g) h
    simp only [ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_apply,
      one_apply_eq_self] at h'
    change inner ℂ f g = inner ℂ ((V t).adjoint f) ((V t).adjoint g)
    rw [ContinuousLinearMap.adjoint_inner_left,h']
  have hSigned (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
      Continuous (fun t => let A := normalSourceOperator F (s t)
        inner ℂ (u t) (partialResolvent A ((r : ℂ) * (1 - (r : ℂ))) (v t) -
          partialResolvent A ((w : ℂ) * (1 - (w : ℂ))) (v t))) := by
    let c := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
    let P := originalInitialGreenDifferenceProfile r w c
    let q (t : T) (x : X) := OrbitSurface.projection (sourceGroup (s t)) (p (t,x))
    let K (t : T) := orbitRegularizedGreenDifferenceKernel (sourceGroup (s t)) P
    let G (t : T) (z : X × X) := conj (f z.1) * (K t (q t z.1) (q t z.2) * g z.2)
    have hf : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
    have hg : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
    have hCont : Continuous (fun t : T => ∫ z : X × X, G t z ∂μ.prod μ) :=
      continuous_actual_original_green_supported_band_pair μ D hD hDM hFull s hs p hp hPM
        r w hr hw g f hg hf
    apply hCont.congr
    intro t
    have hK : Continuous (Function.uncurry (K t)) :=
      continuous_actual_original_abel_green_kernel (s t) r w hr hw
    have hq : ContinuousOn (q t) D := (OrbitSurface.continuous_projection _).comp_continuousOn
      (hp.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨mem_univ _,hx⟩))
    have hP : ContinuousOn (fun a : X × X => K t (q t a.1) (q t a.2)) (D ×ˢ D) :=
      hK.comp_continuousOn ((hq.comp continuous_fst.continuousOn (fun _ ha => ha.1)).prodMk
        (hq.comp continuous_snd.continuousOn (fun _ ha => ha.2)))
    obtain ⟨M,hBound⟩ := (hD.prod hD).exists_bound_of_continuousOn hP
    have hG : Integrable (G t) (μ.prod μ) := by
      have hDom : Integrable (fun z : X × X => max 0 M * (‖f z.1‖ * ‖g z.2‖)) (μ.prod μ) :=
        (hf.norm.mul_prod hg.norm).const_mul _
      have hMeas : AEStronglyMeasurable (G t) (μ.prod μ) := by
        dsimp only [G]
        have hqM : Measurable (q t) := (hQ t).measurable
        have hKM := (hK.measurable.comp ((hqM.comp measurable_fst).prodMk
          (hqM.comp measurable_snd))).aestronglyMeasurable (μ := μ.prod μ)
        exact (hf.aestronglyMeasurable.comp_fst.star).mul (hKM.mul hg.aestronglyMeasurable.comp_snd)
      apply hDom.mono' hMeas
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hFull,Measure.quasiMeasurePreserving_snd.ae hFull] with z h₁ h₂
      have hB := (hBound z ⟨h₁,h₂⟩).trans (le_max_right 0 M)
      simp only [G,norm_mul,Complex.norm_conj]
      calc
        _ ≤ ‖f z.1‖ * (max 0 M * ‖g z.2‖) := by gcongr
        _ = _ := by ring
    rw [integral_prod _ hG]
    have hRead := actual_compact_band_green_difference_readout μ (s t) r w hr hw c P rfl hK
      (B t) (hB t) (C t) (hC t) (hBC t) (q t) (hQ t) (V t) (hV t) (hOff t) g
    have hR (z : ℝ) (hz : 1 < z) :
        literalSourceSphericalGreen (s t) z hz = partialResolvent (normalSourceOperator F (s t))
          ((z : ℂ) * (1 - (z : ℂ))) := by
      rw [literal_source_spherical_green_eq_partialResolvent]
      congr 1
      push_cast
      ring
    dsimp only
    rw [← hR r hr,← hR w hw]
    change (∫ x, ∫ y, G t (x,y) ∂μ ∂μ) =
      inner ℂ ((V t).adjoint f) ((literalSourceSphericalGreen (s t) r hr -
        literalSourceSphericalGreen (s t) w hw) ((V t).adjoint g))
    rw [ContinuousLinearMap.adjoint_inner_left,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hRead] with x hx
    rw [RCLike.inner_apply,hx,← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [G]; ring)
  exact ⟨continuous_actual_pole_coefficient_from_signed_green s hs u v _ (by positivity) hM hPair hSigned,
    continuous_actual_reduced_coefficient_from_signed_green s hs u v _ (by positivity) hM hPair hSigned⟩

end WP.V5.Spectral.SchulzeExact
