import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalGreenNegativeMatrix
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualChartCutoffAdjoint
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedData

/-! The actual chart adjoint sends each fixed smooth torus profile to
the same compact physical test at every original waist. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory UnitAddTorus Topology
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff Manifold Topology ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

private theorem exists_original_chart_zero_extended_profile
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (W : Set ℂ) (hW : IsOpen W) (hUpper : W ⊆ ActualPDE.upperHalfPlaneSet)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' W))
    (ϕ : ℂ → ℂ) (hϕ : Continuous ϕ) (hϕc : HasCompactSupport ϕ) (hϕW : tsupport ϕ ⊆ W) :
    let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
    ∃ g : ActualPDE.Surface Γ → ℂ, Continuous g ∧ HasCompactSupport g ∧
      (∀ x ∉ q '' tsupport ϕ, g x = 0) ∧ ∀ z ∈ W, g (q z) = ϕ z := by
  classical
  let π := OrbitSurface.projection Γ
  let q := π ∘ UpperHalfPlane.ofComplex
  let C := q '' tsupport ϕ
  let c (z : W) : ℍ := ⟨z.val,hUpper z.property⟩
  let e : W → ActualPDE.Surface Γ := π ∘ c
  have hCQ : IsOpenEmbedding c := IsOpenEmbedding.of_comp c UpperHalfPlane.isOpenEmbedding_coe
    hW.isOpenEmbedding_subtypeVal
  have hE : IsOpenEmbedding e := IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((OrbitSurface.continuous_projection Γ).comp hCQ.continuous)
    (fun z w h => Subtype.ext (congrArg UpperHalfPlane.coe (hInj z.property w.property h)))
    ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.comp hCQ.isOpenMap)
  let E := hE.isEmbedding.toHomeomorph
  let g (x : ActualPDE.Surface Γ) : ℂ := if hx : x ∈ range e then ϕ (E.symm ⟨x,hx⟩).val else 0
  have heq (z : W) : e z = q z.val :=
    congrArg π (UpperHalfPlane.ofComplex_apply_of_im_pos (hUpper z.property)).symm
  have hRead (z : ℂ) (hz : z ∈ W) : g (q z) = ϕ z := by
    let w : W := ⟨z,hz⟩
    change g (q w.val) = ϕ w.val
    rw [← heq w,show g (e w) = _ from dite_eq_left (mem_range_self w)]
    exact congrArg (fun x : W => ϕ x.val) (E.symm_apply_apply w)
  have hOff (x : ActualPDE.Surface Γ) (hx : x ∉ C) : g x = 0 := by
    by_cases he : x ∈ range e
    · rw [show g x = _ from dite_eq_left he]
      let w := E.symm ⟨x,he⟩
      have hImage : q w.val = x := (heq w).symm.trans (congrArg Subtype.val (E.apply_symm_apply ⟨x,he⟩))
      exact image_eq_zero_of_notMem_tsupport (fun h => hx ⟨w.val,h,hImage⟩)
    · exact dite_eq_right he
  have hC : IsCompact C := hϕc.image_of_continuousOn (fun z hz =>
    ((OrbitSurface.continuous_projection Γ).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ∞ω))
        (hUpper (hϕW hz))).continuousAt).continuousWithinAt)
  have hgSup : tsupport g ⊆ C := closure_minimal
    (fun x hx => by by_contra hn; exact hx (hOff x hn)) hC.isClosed
  have hgOn : ContinuousOn g (range e) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := (hϕ.comp continuous_subtype_val).comp E.symm.continuous
    apply h.congr
    intro x
    change ϕ (E.symm x).val =
      (if hx : x.val ∈ range e then ϕ (E.symm ⟨x.val,hx⟩).val else 0)
    rw [dite_eq_left x.property]
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun x => by
    by_cases hx : x ∈ range e
    · exact (hgOn x hx).continuousAt (hE.isOpen_range.mem_nhds hx)
    · have hxC : x ∉ C := by
        rintro ⟨z,hz,rfl⟩
        exact hx ⟨⟨z,hϕW hz⟩,heq ⟨z,hϕW hz⟩⟩
      apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC] with y hy
      exact hOff y hy
  exact ⟨g,hg,hC.of_isClosed_subset (isClosed_tsupport g) hgSup,hOff,hRead⟩

/-- A single physical cutoff profile represents the exact chart
adjoint, including the true reciprocal-density factor. -/
theorem exists_actual_normal_chart_adjoint_physical_profile
    (T : Set ℝ≥0) (c : ℂ) (δ : ℝ) (hδ : 0 < δ) (B : ℝ)
    (W : Set ℂ) (hW : IsOpen W) (hWS : W ⊆ physicalHalfOpenSquare c δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η ψ : ℂ → ℂ) (hη : ContDiff ℝ ∞ η) (hψ : Continuous ψ)
    (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
    (U : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s →L[ℂ] Lp ℂ 2 squareTorusMeasure)
    (v : Lp ℂ 2 squareTorusMeasure)
    (hU : let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
      ∀ (s : T) (u : normalSourceHilbert literalNormalSourceFamily s),
        U s u =ᵐ[squareTorusMeasure] fun t => η (p t) *
          u (OrbitSurface.projection (sourceGroup s) (UpperHalfPlane.ofComplex (p t))))
    (hV : v =ᵐ[squareTorusMeasure] ψ ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout) :
    let P := UpperHalfPlane.coe ⁻¹' tsupport η
    let f (x : ℍ) := (((δ^2)⁻¹ * x.im^2 : ℝ) : ℂ) * conj (η (x : ℂ)) * ψ (x : ℂ)
    IsCompact P ∧ Continuous f ∧
      (∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s)) P) ∧
      ∃ u : ∀ s : T, NormalCompactGreenTest s P f,
        ∀ s : T, (U s).adjoint v = (u s).memLp.toLp (u s).value := by
  classical
  dsimp only
  let S := physicalHalfOpenSquare c δ
  let P : Set ℍ := UpperHalfPlane.coe ⁻¹' tsupport η
  let ϕ (z : ℂ) := (((δ^2)⁻¹ * z.im^2 : ℝ) : ℂ) * conj (η z) * ψ z
  let f : ℍ → ℂ := ϕ ∘ UpperHalfPlane.coe
  have hϕ : Continuous ϕ :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_im.pow 2))).mul
      (Complex.continuous_conj.comp hη.continuous)).mul hψ
  have hϕη : tsupport ϕ ⊆ tsupport η := by
    apply closure_minimal _ (isClosed_tsupport η)
    intro x hx
    by_contra hn
    exact hx (by simp [ϕ,image_eq_zero_of_notMem_tsupport hn])
  have hϕc : HasCompactSupport ϕ := hηc.of_isClosed_subset (isClosed_tsupport ϕ) hϕη
  have hPIm : UpperHalfPlane.coe '' P = tsupport η := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hz
      let w : ℍ := ⟨z,hUpper (hWS (hηW hz))⟩
      exact ⟨w,hz,rfl⟩
  have hPC : IsCompact P := UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr
    (by rw [hPIm]; exact hηc)
  have hPInj (s : T) : InjOn (OrbitSurface.projection (sourceGroup s)) P :=
    (hInj s).mono (fun y hy => hWS (hηW hy))
  refine ⟨hPC,hϕ.comp UpperHalfPlane.continuous_coe,hPInj,?_⟩
  have hTest (s : T) : ∃ u : NormalCompactGreenTest s P f,
      (U s).adjoint v = u.memLp.toLp u.value := by
    let Γ := sourceGroup s
    let : DiscreteTopology Γ := literalNormalSourceFamily.discrete s
    let : IsCancelSMul Γ ℍ := literalNormalSourceFamily.free s
    let π := OrbitSurface.projection Γ
    let q := π ∘ UpperHalfPlane.ofComplex
    have hQS : ContinuousOn q S := by
      intro z hz
      exact ((OrbitSurface.continuous_projection Γ).continuousAt.comp
        (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ∞ω))
          (hUpper hz)).continuousAt).continuousWithinAt
    have hQI : InjOn q S := by
      intro x hx y hy he
      have hX := UpperHalfPlane.ofComplex_apply_of_im_pos (hUpper hx)
      have hY := UpperHalfPlane.ofComplex_apply_of_im_pos (hUpper hy)
      have hxy := hInj s (show UpperHalfPlane.ofComplex x ∈ UpperHalfPlane.coe ⁻¹' S by
        rw [hX]
        exact hx) (show UpperHalfPlane.ofComplex y ∈ UpperHalfPlane.coe ⁻¹' S by
        rw [hY]
        exact hy) he
      simpa only [hX,hY] using congrArg UpperHalfPlane.coe hxy
    have hImage : MeasurableSet (q '' S) :=
      (measurableSet_physicalHalfOpenSquare c δ hδ).image_of_continuousOn_injOn hQS hQI
    obtain ⟨g,hgCont,hgCompact,hgOff,hgRead⟩ := exists_original_chart_zero_extended_profile Γ
      W hW (hWS.trans hUpper) ((hInj s).mono (Set.preimage_mono hWS))
      ϕ hϕ hϕc (hϕη.trans hηW)
    have hImg : q '' tsupport ϕ ⊆ π '' P := by
      rintro _ ⟨z,hz,rfl⟩
      have hZ : 0 < z.im := hUpper (hWS (hηW (hϕη hz)))
      refine ⟨⟨z,hZ⟩,hϕη hz,?_⟩
      exact congrArg π (UpperHalfPlane.ofComplex_apply_of_im_pos hZ).symm
    have hReadPhysical (z : ℂ) (hz : z ∈ S) : g (q z) = ϕ z := by
      by_cases hw : z ∈ W
      · exact hgRead z hw
      · have hOff : q z ∉ q '' tsupport ϕ := by
          rintro ⟨w,hw',he⟩
          have hwW := hηW (hϕη hw')
          exact hw ((hQI (hWS hwW) hz he) ▸ hwW)
        rw [hgOff (q z) hOff,image_eq_zero_of_notMem_tsupport (fun h => hw (hηW (hϕη h)))]
    let w : NormalCompactGreenTest s P f :=
      ⟨g,hgCont,hgCompact,
        fun x hx => hgOff x (fun h => hx (hImg h)),fun x hx => by
          have he := hReadPhysical (x : ℂ) (hWS (hηW hx))
          change g (π x) = ϕ (x : ℂ)
          simpa only [q,Function.comp_apply,UpperHalfPlane.ofComplex_apply] using he⟩
    refine ⟨w,?_⟩
    exact actual_chart_cutoff_adjoint_of_compact_lift Γ c δ hδ B hUpper hHeight (hInj s)
      η ψ hη.continuous.measurable hψ.measurable (U s) v g w.memLp (hU s) hV hImage
      (fun x hx => hgOff x (fun h => hx (image_mono (hϕη.trans (hηW.trans hWS)) h)))
      hReadPhysical
  choose u hu using hTest
  exact ⟨u,hu⟩

/-- A fixed smooth physical profile represents the original chart adjoint. -/
theorem exists_actual_normal_chart_adjoint_compact_profile
    (T : Set ℝ≥0) (c : ℂ) (δ : ℝ) (hδ : 0 < δ) (B : ℝ)
    (W : Set ℂ) (hW : IsOpen W) (hWS : W ⊆ physicalHalfOpenSquare c δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η ψ : ℂ → ℂ) (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
    (U : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s →L[ℂ] Lp ℂ 2 squareTorusMeasure)
    (v : Lp ℂ 2 squareTorusMeasure)
    (hU : let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
      ∀ (s : T) (u : normalSourceHilbert literalNormalSourceFamily s),
        U s u =ᵐ[squareTorusMeasure] fun t => η (p t) *
          u (OrbitSurface.projection (sourceGroup s) (UpperHalfPlane.ofComplex (p t))))
    (hV : v =ᵐ[squareTorusMeasure] ψ ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout) :
    ∃ (P : Set ℍ) (f : ℍ → ℂ), IsCompact P ∧ Continuous f ∧
      (∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s)) P) ∧
      ∃ u : ∀ s : T, NormalCompactGreenTest s P f,
        ∀ s : T, (U s).adjoint v = (u s).memLp.toLp (u s).value := by
  obtain ⟨hP,hf,hPI,u,hu⟩ := exists_actual_normal_chart_adjoint_physical_profile
    T c δ hδ B W hW hWS hUpper hHeight hInj η ψ hη hψ.continuous hηc hηW U v hU hV
  exact ⟨_,_,hP,hf,hPI,u,hu⟩

end WP.V5.Spectral.SchulzeExact
