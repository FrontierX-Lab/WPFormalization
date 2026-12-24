import Papers.WP.Proof.Geometry.ActualProjectedSheetChart
import Papers.WP.Proof.Spectral.Cheeger.CompactGraphSlide
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicChartRadialMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalPlacement

/-! Compact ambient graph slides in a projection-injective sheet of the
original cut, with the formula on each original lifted parameter. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

section CurveMotionCoverLift

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- The actual covering lift of an ambient cut motion agrees pointwise
with any continuous original lifted curve motion projecting to that same
ambient motion along its original initial curve. -/
theorem CompactCutIsotopy.coverLift_eq_of_projected_curve_motion
    {X : Type*} [TopologicalSpace X] (A : CompactCutIsotopy Γ C)
    (L : C(unitInterval × X, ℍ))
    (hAction : ∀ (t : unitInterval) (x : X),
      OrbitSurface.projection Γ (L (t, x)) =
        A.map t.val (OrbitSurface.projection Γ (L (0, x)))) :
    ∀ (t : unitInterval) (x : X), A.coverLift (t, L (0, x)) = L (t, x) := by
  intro t x
  let lift (v : unitInterval) := A.coverLift (v, L (0, x))
  let path (v : unitInterval) := L (v, x)
  have hLift : Continuous lift := A.coverLift.continuous.comp (continuous_id.prodMk continuous_const)
  have hPath : Continuous path := L.continuous.comp (continuous_id.prodMk continuous_const)
  have hProjection : OrbitSurface.projection Γ ∘ lift = OrbitSurface.projection Γ ∘ path := by
    funext v
    exact (A.coverLift_projected v (L (0, x))).trans (hAction v x).symm
  have hStart : lift 0 = path 0 := A.coverLift_zero (L (0, x))
  exact congrFun ((OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
    hLift hPath hProjection 0 hStart) t

end CurveMotionCoverLift

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Move an original graph in a projection-injective sheet with support
in the original physical cut interior, preserving its written parameter. -/
theorem exists_actual_cut_graphSlide
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn (OrbitSurface.projection Γ) Ω)
    (hInside : OrbitSurface.projection Γ '' Ω ⊆ interior (imageDomain Γ C))
    (Q : ℂ ≃L[ℝ] ℝ × ℝ) {a b : ℝ}
    (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hAgree : EqOn f g (Ioo a b)ᶜ)
    (hTrack : Q.symm '' graphSlideTrack a b f g ⊆ ((↑) : ℍ → ℂ) '' Ω) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ OrbitSurface.projection Γ '' Ω → A.map t x = x) ∧
      ∀ t x, x ∈ Icc a b →
        A.map t (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (Q.symm (x, f x)))) =
          OrbitSurface.projection Γ (UpperHalfPlane.ofComplex
            (Q.symm (x, f x + Real.smoothTransition t * (g x - f x)))) := by
  obtain ⟨e, hSource, hTarget, heSymm, heSmooth, heInv⟩ :=
    OrbitSurface.exists_smooth_openProjection_chart Γ Ω hΩ hInj
  let U := Q.symm ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage Q.symm.continuous
  have hIn : graphSlideTrack a b f g ⊆ U := by
    intro p hp
    change Q.symm p ∈ e.target
    rw [hTarget]
    exact hTrack ⟨p, hp, rfl⟩
  obtain ⟨G, S, hGzero, hGSmooth, hGInv, hS, hSSub, hGFix, hGGraph⟩ :=
    exists_supported_smooth_graphSlide f g hf hg hAgree U hU hIn
  let E := Q.toHomeomorph
  let F (t : ℝ) : ℂ ≃ₜ ℂ := (E.trans (G t)).trans E.symm
  have hFzero : F 0 = Homeomorph.refl _ := by
    rw [show F 0 = (E.trans (G 0)).trans E.symm from rfl, hGzero]
    ext z
    simp
  have hFSmooth : ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) :=
    Q.symm.contDiff.comp (hGSmooth.comp (contDiff_fst.prodMk (Q.contDiff.comp contDiff_snd)))
  have hFInv (t : ℝ) : ContDiff ℝ ∞ ((F t).symm : ℂ → ℂ) :=
    Q.symm.contDiff.comp ((hGInv t).comp Q.contDiff)
  let B := Q.symm '' S
  have hB : IsCompact B := hS.image Q.symm.continuous
  have hBSub : B ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact hSSub hp
  have hFFix (t : ℝ) (z : ℂ) (hz : z ∉ B) : F t z = z := by
    have hOutside : Q z ∉ S := fun h => hz ⟨Q z, h, Q.symm_apply_apply z⟩
    change Q.symm (G t (Q z)) = z
    rw [hGFix t _ hOutside, Q.symm_apply_apply]
  obtain ⟨A, K, hStart, hSmooth, hInv, hK, hKSub, hFix, hChart⟩ :=
    exists_supported_chart_motion e.toPartialEquiv e.open_source heSmooth heInv
      F hFzero hFSmooth hFInv B hB hBSub hFFix
  refine ⟨⟨A, hStart, hSmooth, hInv, ⟨K, hK, hKSub.trans (hSource.symm ▸ hInside), hFix⟩⟩,
    fun t x hx => hFix t x (fun h => hx (hSource ▸ hKSub h)), ?_⟩
  intro t x hx
  let z := Q.symm (x, f x)
  have hz : z ∈ e.target := hIn ⟨(x, 0), ⟨hx, ⟨le_rfl, zero_le_one⟩⟩, by simp⟩
  have hEval : F t z = Q.symm (x, f x + Real.smoothTransition t * (g x - f x)) := by
    change Q.symm (G t (Q (Q.symm (x, f x)))) = _
    rw [Q.apply_symm_apply, hGGraph]
  change A t (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z)) = _
  calc
    A t (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z)) = A t (e.symm z) :=
      congrArg (fun y => A t y) (heSymm z).symm
    _ = e.symm (F t (e.toPartialEquiv (e.symm z))) :=
      hChart t (e.symm z) (e.map_target hz)
    _ = e.symm (F t z) :=
      congrArg (fun w => e.symm (F t w)) (e.right_inv hz)
    _ = _ := by rw [hEval, heSymm]

/-- A supported graph slide carries each point of the original lift to
the prescribed point in the very same sheet, at its original parameter. -/
theorem exists_actual_cut_graphSlide_with_cover
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn (OrbitSurface.projection Γ) Ω)
    (hInside : OrbitSurface.projection Γ '' Ω ⊆ interior (imageDomain Γ C))
    (Q : ℂ ≃L[ℝ] ℝ × ℝ) {a b : ℝ}
    (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hAgree : EqOn f g (Ioo a b)ᶜ)
    (hTrack : Q.symm '' graphSlideTrack a b f g ⊆ ((↑) : ℍ → ℂ) '' Ω) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ OrbitSurface.projection Γ '' Ω → A.map t x = x) ∧
      ∀ (t : unitInterval) (x : ℝ), x ∈ Icc a b →
        A.coverLift (t, UpperHalfPlane.ofComplex (Q.symm (x, f x))) =
          UpperHalfPlane.ofComplex
            (Q.symm (x, f x + Real.smoothTransition t.val * (g x - f x))) := by
  obtain ⟨A, hFix, hAction⟩ := exists_actual_cut_graphSlide Γ Ω hΩ hInj hInside
    Q f g hf hg hAgree hTrack
  let P (p : unitInterval × ↥(Icc a b)) : ℂ :=
    Q.symm (p.2.val, f p.2.val + Real.smoothTransition p.1.val * (g p.2.val - f p.2.val))
  have hP : Continuous P :=
    Q.symm.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      ((hf.continuous.comp (continuous_subtype_val.comp continuous_snd)).add
        ((Real.smoothTransition.continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
          ((hg.continuous.sub hf.continuous).comp (continuous_subtype_val.comp continuous_snd)))))
  let L (p : unitInterval × ↥(Icc a b)) : ℍ := UpperHalfPlane.ofComplex (P p)
  have hLVal (p : unitInterval × ↥(Icc a b)) : (L p : ℂ) = P p := by
    have hChart : P p ∈ ((↑) : ℍ → ℂ) '' Ω := hTrack
      ⟨_, ⟨(p.2.val, Real.smoothTransition p.1.val),
        ⟨p.2.property, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩, rfl⟩
    obtain ⟨z, _, hz⟩ := hChart
    change (UpperHalfPlane.ofComplex (P p) : ℂ) = P p
    rw [← hz, UpperHalfPlane.ofComplex_apply]
  let G : C(unitInterval × ↥(Icc a b), ℍ) :=
    ⟨L, UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr <| hP.congr (fun p => (hLVal p).symm)⟩
  have h0 (x : ↥(Icc a b)) :
      G (0, x) = UpperHalfPlane.ofComplex (Q.symm (x.val, f x.val)) := by
    change L (0, x) = _
    simp [L, P]
  have hProject (t : unitInterval) (x : ↥(Icc a b)) :
      OrbitSurface.projection Γ (G (t, x)) =
        A.map t.val (OrbitSurface.projection Γ (G (0, x))) := by
    rw [h0]
    exact (hAction t.val x.val x.property).symm
  refine ⟨A, hFix, fun t x hx => ?_⟩
  have hLift := A.coverLift_eq_of_projected_curve_motion G hProject t ⟨x, hx⟩
  rw [h0] at hLift
  exact hLift

end WP.Spectral.RelativeGeodesic
