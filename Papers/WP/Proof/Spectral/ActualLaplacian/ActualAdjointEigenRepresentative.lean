import Papers.WP.Proof.Spectral.ActualLaplacian.ActualChartAdjointRegularity
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ContDiff ComplexConjugate ENNReal Manifold Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Stage1.MarkedQuotientTransport

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- At every actual quotient point, the adjoint eigenvector has a locally
smooth representative and solves the pointwise equation on its actual branch. -/
theorem locally_represented_adjoint_forced_vector_complex
    (f : H Γ) (eigenvalue : ℂ) (source : ActualPDE.Surface Γ → ℂ)
    (hSource : ActualPDE.IsSmoothSquareIntegrable Γ source) (hSourceMeas : Measurable source)
    (hf : (f, eigenvalue • f + hSource.2.toLp source) ∈ (compactCoreGraph Γ).adjoint)
    (p : ActualPDE.Surface Γ) :
    ∃ U : Set (ActualPDE.Surface Γ), IsOpen U ∧ p ∈ U ∧
      ∃ u : ActualPDE.Surface Γ → ℂ,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) u U ∧
        u =ᵐ[(ActualPDE.surfaceArea Γ).restrict U] (f : ActualPDE.Surface Γ → ℂ) ∧
        ∃ w : ℍ, OrbitSurface.projection Γ w = p ∧
          ActualPDE.positiveHyperbolicExpression Γ u w = (eigenvalue : ℂ) * u p + source p := by
  classical
  let e := chartAt ℂ p
  let z := e p
  have hz : z ∈ e.target := mem_chart_target ℂ p
  obtain ⟨r, hr, hrsub, a, ha, haAe, haPDE⟩ :=
    actual_adjoint_forced_local_smooth_complex Γ f eigenvalue source hSource hSourceMeas hf p z hz
  let B := ball z r
  let U := e.symm '' B
  have hU : IsOpen U := e.isOpen_image_symm_of_subset_target isOpen_ball hrsub
  have hp : p ∈ U := ⟨z, mem_ball_self hr, e.left_inv (mem_chart_source ℂ p)⟩
  have hUs : U ⊆ e.source :=
    fun x ⟨w, hw, hx⟩ => hx ▸ e.map_target (hrsub hw)
  let v (w : ℂ) := conj (a w)
  let u := e.source.piecewise (v ∘ e) (fun _ => (0 : ℂ))
  let L : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  have hv : ContDiff ℝ ∞ v := L.contDiff.comp ha
  have hUeq {x : ActualPDE.Surface Γ} (hx : x ∈ e.source) : u x = v (e x) :=
    piecewise_eq_of_mem _ _ _ hx
  have hMeas : Measurable u :=
    (hv.continuous.comp_continuousOn e.continuousOn).measurable_piecewise
      continuous_const.continuousOn e.open_source.measurableSet
  have hSmooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) u U := by
    intro x hx
    have hx' : x ∈ e.source := hUs hx
    have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) p) hx'
    have hc' := (WP.Geometry.HyperbolicCusps.real_contMDiffAt_of_complex hc).of_le (by simp : (⊤ : ℕ∞) ≤ (ω : ℕ∞ω))
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hx'
    have hGerm : u =ᶠ[𝓝 x] (v ∘ e) := hNear.mono fun _ hy => hUeq hy
    exact ((hv.contDiffAt.contMDiffAt.comp x hc').congr_of_eventuallyEq hGerm).contMDiffWithinAt
  let ρ (w : ℂ) := ENNReal.ofReal (1 / w.im ^ 2)
  let ν := (volume.restrict B).withDensity ρ
  have hMap : MeasurePreserving e.symm ν ((ActualPDE.surfaceArea Γ).restrict U) :=
    old_chart_inverse_measurePreserving Γ p isOpen_ball.measurableSet hrsub
  have hBa : ∀ᵐ w ∂ν, w ∈ B :=
    (withDensity_absolutelyContinuous (volume.restrict B) ρ).ae_le
      (ae_restrict_mem isOpen_ball.measurableSet)
  have hAv : ∀ᵐ w ∂ν, a w = conj (f (e.symm w)) :=
    (withDensity_absolutelyContinuous (volume.restrict B) ρ).ae_le haAe
  have hAe : u =ᵐ[(ActualPDE.surfaceArea Γ).restrict U] (f : ActualPDE.Surface Γ → ℂ) := by
    rw [← hMap.map_eq]
    apply (ae_map_iff hMap.measurable.aemeasurable (measurableSet_eq_fun hMeas
      (Lp.stronglyMeasurable f).measurable)).2
    filter_upwards [hBa, hAv] with w hw he
    have hwt := hrsub hw
    rw [hUeq (e.map_target hwt), e.right_inv hwt]
    simp only [v, he, Complex.conj_conj]
  have hzpos := oldChart_target_im Γ p z hz
  let w : ℍ := ⟨z, hzpos⟩
  have hπw : OrbitSurface.projection Γ w = p := by
    have he := oldChart_inverse Γ p z
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos] at he
    exact he.symm.trans (e.left_inv (mem_chart_source ℂ p))
  have hLift : ActualPDE.zeroExtendedLift Γ u =ᶠ[𝓝 z] v := by
    filter_upwards [e.open_target.mem_nhds hz] with s hs
    have hpos := oldChart_target_im Γ p s hs
    have he := oldChart_inverse Γ p s
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos] at he
    have he' : e.symm s = OrbitSurface.projection Γ ⟨s, hpos⟩ := he
    unfold ActualPDE.zeroExtendedLift
    rw [dite_eq_left hpos, ← he', hUeq (e.map_target hs), e.right_inv hs]
  have ha2 : ContDiffAt ℝ 2 a z := ha.contDiffAt.of_le (by simp)
  have hL := ha2.laplacian_CLM_comp_left (l := L)
  change Laplacian.laplacian v z = conj (Laplacian.laplacian a z) at hL
  have hvPDE : Laplacian.laplacian v z =
      (-(eigenvalue : ℂ) / (z.im : ℂ) ^ 2) * v z - source p / (z.im : ℂ) ^ 2 := by
    rw [hL, haPDE (mem_ball_self hr)]
    change conj ((-conj eigenvalue / (z.im : ℂ) ^ 2) * a z -
      conj (source (e.symm (e p))) / (z.im : ℂ) ^ 2) = _
    rw [e.left_inv (mem_chart_source ℂ p)]
    simp [v]
  refine ⟨U, hU, hp, u, hSmooth, hAe, w, hπw, ?_⟩
  have hLapl := (InnerProductSpace.laplacian_congr_nhds hLift).eq_of_nhds
  change -((z.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian (ActualPDE.zeroExtendedLift Γ u) z =
    (eigenvalue : ℂ) * u p + source p
  rw [hLapl, hvPDE, hUeq (mem_chart_source ℂ p)]
  push_cast
  have hn : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzpos.ne'
  field_simp [hn] <;> ring

/-- Assemble the smooth local representatives by their uniqueness on open
overlaps, yielding an actual quotient eigensection of the original L² vector. -/
theorem actual_adjoint_forced_vector_has_smooth_section_complex
    (f : H Γ) (eigenvalue : ℂ) (source : ActualPDE.Surface Γ → ℂ)
    (hSource : ActualPDE.IsSmoothSquareIntegrable Γ source) (hSourceMeas : Measurable source)
    (hf : (f, eigenvalue • f + hSource.2.toLp source) ∈ (compactCoreGraph Γ).adjoint) :
    ∃ u : ActualPDE.Surface Γ → ℂ, ActualPDE.IsSmoothSquareIntegrable Γ u ∧
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
        (eigenvalue : ℂ) * u (OrbitSurface.projection Γ z) + source (OrbitSurface.projection Γ z)) ∧
      u =ᵐ[ActualPDE.surfaceArea Γ] (f : ActualPDE.Surface Γ → ℂ) := by
  classical
  choose U hOpen hMem g hSmooth hAe branch hBranch hPDE using
    fun p : ActualPDE.Surface Γ => locally_represented_adjoint_forced_vector_complex Γ f eigenvalue source hSource hSourceMeas hf p
  let u (x : ActualPDE.Surface Γ) := g x x
  have hAgree (p : ActualPDE.Surface Γ) : EqOn u (g p) (U p) := by
    intro x hx
    have hOpp : IsOpen (U x ∩ U p) := (hOpen x).inter (hOpen p)
    have hAE : g x =ᵐ[(ActualPDE.surfaceArea Γ).restrict (U x ∩ U p)] g p := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left : U x ∩ U p ⊆ U x) (hAe x),
        ae_restrict_of_ae_restrict_of_subset (inter_subset_right : U x ∩ U p ⊆ U p)
          (hAe p)] with _ hx' hp'
      exact hx'.trans hp'.symm
    exact Measure.eqOn_open_of_ae_eq hAE hOpp
      ((hSmooth x).continuousOn.mono inter_subset_left)
      ((hSmooth p).continuousOn.mono inter_subset_right) ⟨hMem x, hx⟩
  have hGerm (p : ActualPDE.Surface Γ) : u =ᶠ[𝓝 p] g p := by
    have hNear : ∀ᶠ x in 𝓝 p, x ∈ U p := (hOpen p).mem_nhds (hMem p)
    exact hNear.mono fun _ hx => hAgree p hx
  have huSm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) u := by
    intro p
    exact ((hSmooth p p (hMem p)).contMDiffAt ((hOpen p).mem_nhds (hMem p))).congr_of_eventuallyEq
      (hGerm p)
  have hCover : univ ⊆ ⋃ p, U p := fun p _ => mem_iUnion.mpr ⟨p, hMem p⟩
  obtain ⟨S, hCount, hS⟩ := isLindelof_univ.elim_countable_subcover U hOpen hCover
  have hGlobalAe : u =ᵐ[ActualPDE.surfaceArea Γ] (f : ActualPDE.Surface Γ → ℂ) := by
    have hAll (p : ActualPDE.Surface Γ) : ∀ᵐ x ∂ActualPDE.surfaceArea Γ, x ∈ U p → u x = f x := by
      apply (ae_restrict_iff' (hOpen p).measurableSet).mp
      filter_upwards [ae_restrict_mem (hOpen p).measurableSet, hAe p] with x hx he
      exact (hAgree p hx).trans he
    have hx : ∀ᵐ x ∂ActualPDE.surfaceArea Γ, ∀ p ∈ S, x ∈ U p → u x = f x :=
      (ae_ball_iff hCount).mpr (fun p _ => hAll p)
    filter_upwards [hx] with x hx
    obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    exact hx p hp hxU
  have huLp : MemLp u 2 (ActualPDE.surfaceArea Γ) := (memLp_congr_ae hGlobalAe).mpr (Lp.memLp f)
  have huLift : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ u) ActualPDE.upperHalfPlaneSet := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hUp := (WP.Geometry.HyperbolicCusps.real_contMDiffAt_of_complex
      (UpperHalfPlane.contMDiffAt_ofComplex hz')).of_le
      (show (⊤ : ℕ∞) ≤ (ω : ℕ∞ω) by simp)
    have hProj := (WP.Geometry.HyperbolicCusps.real_contMDiffAt_of_complex
      (OrbitSurface.analytic_projection Γ (UpperHalfPlane.ofComplex z))).of_le
      (show (⊤ : ℕ∞) ≤ (ω : ℕ∞ω) by simp)
    have h := ((huSm _).comp z (hProj.comp z hUp)).contDiffAt
    have he : ActualPDE.zeroExtendedLift Γ u =ᶠ[𝓝 z]
        (u ∘ OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz'] with w hw
      simp only [ActualPDE.zeroExtendedLift, dite_eq_left hw, Function.comp_apply,
        UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    exact (h.congr_of_eventuallyEq he).contDiffWithinAt
  refine ⟨u, ⟨huLift, huLp⟩, ?_, hGlobalAe⟩
  intro z
  let p := OrbitSurface.projection Γ z
  let w := branch p
  have hw : OrbitSurface.projection Γ w = p := hBranch p
  have hLocal : ActualPDE.zeroExtendedLift Γ u =ᶠ[𝓝 (w : ℂ)]
      ActualPDE.zeroExtendedLift Γ (g p) := by
    have hc : ContinuousAt (OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex) (w : ℂ) :=
      (OrbitSurface.continuous_projection Γ).continuousAt.comp
        ((UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ∞ω)) w.im_pos).continuousAt)
    have ht : Tendsto (OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex) (𝓝 (w : ℂ)) (𝓝 p) := by
      simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply, hw] using hc.tendsto
    filter_upwards [ht.eventually (hGerm p), UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds w.im_pos]
      with y hy hpos
    simp only [ActualPDE.zeroExtendedLift, dite_eq_left hpos, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos hpos] at hy ⊢
    exact hy
  have hwPDE : ActualPDE.positiveHyperbolicExpression Γ u w = (eigenvalue : ℂ) * u p + source p := by
    have he := (InnerProductSpace.laplacian_congr_nhds hLocal).eq_of_nhds
    dsimp only [ActualPDE.positiveHyperbolicExpression]
    rw [he, hAgree p (hMem p)]
    exact hPDE p
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp hw
  rw [← hγ, OrbitSurface.projection_smul, hw]
  exact (actual_positive_expression_invariant Γ u huLift γ w).trans hwPDE

/-- At every actual quotient point, the adjoint eigenvector has a locally
smooth representative and solves the pointwise equation on its actual branch. -/
theorem locally_represented_adjoint_forced_vector
    (f : H Γ) (eigenvalue : ℝ) (source : ActualPDE.Surface Γ → ℂ)
    (hSource : ActualPDE.IsSmoothSquareIntegrable Γ source) (hSourceMeas : Measurable source)
    (hf : (f, (eigenvalue : ℂ) • f + hSource.2.toLp source) ∈ (compactCoreGraph Γ).adjoint)
    (p : ActualPDE.Surface Γ) :
    ∃ U : Set (ActualPDE.Surface Γ), IsOpen U ∧ p ∈ U ∧
      ∃ u : ActualPDE.Surface Γ → ℂ,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) u U ∧
        u =ᵐ[(ActualPDE.surfaceArea Γ).restrict U] (f : ActualPDE.Surface Γ → ℂ) ∧
        ∃ w : ℍ, OrbitSurface.projection Γ w = p ∧
          ActualPDE.positiveHyperbolicExpression Γ u w = (eigenvalue : ℂ) * u p + source p :=
  locally_represented_adjoint_forced_vector_complex Γ f (eigenvalue : ℂ) source hSource hSourceMeas hf p

/-- Assemble the smooth local representatives by their uniqueness on open
overlaps, yielding an actual quotient eigensection of the original L² vector. -/
theorem actual_adjoint_forced_vector_has_smooth_section
    (f : H Γ) (eigenvalue : ℝ) (source : ActualPDE.Surface Γ → ℂ)
    (hSource : ActualPDE.IsSmoothSquareIntegrable Γ source) (hSourceMeas : Measurable source)
    (hf : (f, (eigenvalue : ℂ) • f + hSource.2.toLp source) ∈ (compactCoreGraph Γ).adjoint) :
    ∃ u : ActualPDE.Surface Γ → ℂ, ActualPDE.IsSmoothSquareIntegrable Γ u ∧
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
        (eigenvalue : ℂ) * u (OrbitSurface.projection Γ z) + source (OrbitSurface.projection Γ z)) ∧
      u =ᵐ[ActualPDE.surfaceArea Γ] (f : ActualPDE.Surface Γ → ℂ) :=
  actual_adjoint_forced_vector_has_smooth_section_complex Γ f (eigenvalue : ℂ) source hSource hSourceMeas hf

private theorem zero_smoothSquareIntegrable :
    ActualPDE.IsSmoothSquareIntegrable Γ (0 : ActualPDE.Surface Γ → ℂ) := by
  refine ⟨?_, MemLp.zero⟩
  have h : ActualPDE.zeroExtendedLift Γ (0 : ActualPDE.Surface Γ → ℂ) = 0 := by
    funext w
    simp [ActualPDE.zeroExtendedLift]
  rw [h]
  exact contDiffOn_const

/-- At every actual quotient point, the adjoint eigenvector has a locally
smooth representative and solves the pointwise equation on its actual branch. -/
theorem locally_represented_adjoint_eigenvector
    (f : H Γ) (eigenvalue : ℝ) (hf : (f, (eigenvalue : ℂ) • f) ∈ (compactCoreGraph Γ).adjoint)
    (p : ActualPDE.Surface Γ) :
    ∃ U : Set (ActualPDE.Surface Γ), IsOpen U ∧ p ∈ U ∧
      ∃ u : ActualPDE.Surface Γ → ℂ,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) u U ∧
        u =ᵐ[(ActualPDE.surfaceArea Γ).restrict U] (f : ActualPDE.Surface Γ → ℂ) ∧
        ∃ w : ℍ, OrbitSurface.projection Γ w = p ∧
          ActualPDE.positiveHyperbolicExpression Γ u w = (eigenvalue : ℂ) * u p := by
  have hf' : (f, (eigenvalue : ℂ) • f + (zero_smoothSquareIntegrable Γ).2.toLp 0) ∈
      (compactCoreGraph Γ).adjoint := by
    simpa using hf
  simpa using locally_represented_adjoint_forced_vector Γ f eigenvalue 0
    (zero_smoothSquareIntegrable Γ) measurable_const hf' p

/-- Assemble the smooth local representatives by their uniqueness on open
overlaps, yielding an actual quotient eigensection of the original L² vector. -/
theorem actual_adjoint_eigenvector_has_smooth_section
    (f : H Γ) (eigenvalue : ℝ) (hf : (f, (eigenvalue : ℂ) • f) ∈ (compactCoreGraph Γ).adjoint) :
    ∃ u : ActualPDE.Surface Γ → ℂ, ActualPDE.IsEigenSection Γ eigenvalue u ∧
      u =ᵐ[ActualPDE.surfaceArea Γ] (f : ActualPDE.Surface Γ → ℂ) := by
  have hf' : (f, (eigenvalue : ℂ) • f + (zero_smoothSquareIntegrable Γ).2.toLp 0) ∈
      (compactCoreGraph Γ).adjoint := by
    simpa using hf
  obtain ⟨u, hu, hP, hAE⟩ := actual_adjoint_forced_vector_has_smooth_section Γ f eigenvalue
    0 (zero_smoothSquareIntegrable Γ) measurable_const hf'
  exact ⟨u, ⟨hu, fun z => by simpa using hP z⟩, hAE⟩

end WP.V5.Task2.CriticalMoving.ActualOperator
