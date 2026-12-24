import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicRadialCoordinate
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingPhysicalKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredCompactBandOperator
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredEndInclusion
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The true compact transition band of the cyclic model has its exact
measured embedding into the original moving quotient. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

set_option maxHeartbeats 1600000 in
-- The restricted model and original quotient measures use the same physical set.
/-- A complete original cyclic area chart with a compact radial
subperiod induces the true original measured band restriction. -/
theorem exists_actual_embedded_cyclic_band
    (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (a : OrbitSurface H → ℝ) (ha : Continuous a) (A A₁ : ℝ) (hAA : A ≤ A₁)
    (p : ℝ × ℝ → ℍ)
    (hC : ContinuousOn p (Icc A A₁ ×ˢ Icc 0 1))
    (hInside : MapsTo p (Icc A A₁ ×ˢ Icc 0 1) V)
    (hCover : ∀ x : OrbitSurface H, a x ∈ Icc A A₁ →
      ∃ y ∈ Icc A A₁ ×ˢ Ico 0 1, OrbitSurface.projection H (p y) = x)
    (hR : ∀ y ∈ Icc A A₁ ×ˢ Icc 0 1, a (OrbitSurface.projection H (p y)) = y.1)
    (hSheet : InjOn (OrbitSurface.projection H ∘ p) (Icc A A₁ ×ˢ Ico 0 1))
    (μ : Measure (ℝ × ℝ))
    (hμ : MeasurePreserving (OrbitSurface.projection H ∘ p) μ (OrbitSurface.area H))
    (hRadμ : ∀ᵐ x ∂μ, a (OrbitSurface.projection H (p x)) = x.1)
    (hBandμ : μ.restrict (Icc A A₁ ×ˢ (univ : Set ℝ)) = literalPinchingBandArea A A₁) :
    let ν := literalPinchingBandArea A A₁
    let q := OrbitSurface.projection G ∘ p
    ∃ B : Set (OrbitSurface G), IsCompact B ∧ MeasurePreserving q ν ((OrbitSurface.area G).restrict B) ∧
      ∃ L : ActualPDE.L2Space G →L[ℂ] Lp ℂ 2 ν,
        ‖L‖ ≤ 1 ∧ Isometry L.adjoint ∧
        (∀ f : ActualPDE.L2Space G, L f =ᵐ[ν] f ∘ q) ∧
        ∀ g : Lp ℂ 2 ν, ∀ᵐ x ∂(OrbitSurface.area G), x ∉ B → L.adjoint g x = 0 := by
  dsimp only
  let ν := literalPinchingBandArea A A₁
  let qH := OrbitSurface.projection H ∘ p
  let qG := OrbitSurface.projection G ∘ p
  let B := a ⁻¹' Icc A A₁
  let X := OrbitSurface.projection H '' V
  let Y := OrbitSurface.projection G '' V
  let e := SubgroupLoops.inclusion H G hHG
  let S := Icc A A₁ ×ˢ Ico (0 : ℝ) 1
  let K := Icc A A₁ ×ˢ Icc (0 : ℝ) 1
  have hSK : S ⊆ K := prod_mono subset_rfl Ico_subset_Icc_self
  have hBX : B ⊆ X := by
    intro y hy
    obtain ⟨x,hx,he⟩ := hCover y hy
    exact ⟨p x,hInside (hSK hx),he⟩
  have hBand : B = qH '' K := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,he⟩ := hCover y hy
      exact ⟨x,hSK hx,he⟩
    · rintro ⟨x,hx,rfl⟩
      change a (OrbitSurface.projection H (p x)) ∈ Icc A A₁
      rw [hR x hx]
      exact hx.1
  have hB : IsCompact B := by
    rw [hBand]
    exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((OrbitSurface.continuous_projection H).comp_continuousOn hC)
  have heB : IsCompact (e '' B) := hB.image e.continuous
  have hE : MeasurePreserving e ((OrbitSurface.area H).restrict X)
      ((OrbitSurface.area G).restrict Y) :=
    end_inclusion_measurePreserving H G hHG V hV hSat hFibre
  have hIn : InjOn e X := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    change SubgroupLoops.inclusion H G hHG (OrbitSurface.projection H x) =
      SubgroupLoops.inclusion H G hHG (OrbitSurface.projection H y) at hxy
    rw [SubgroupLoops.inclusion_projection,SubgroupLoops.inclusion_projection] at hxy
    exact hFibre x hx y hy hxy
  have hPre : e ⁻¹' (e '' B) ∩ X = B := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,hxy⟩,hX⟩
      exact hIn (hBX hy) hX hxy ▸ hy
    · intro h
      exact ⟨mem_image_of_mem e h,hBX h⟩
  have hY : e '' B ⊆ Y := by
    rintro _ ⟨_,h,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hBX h
    refine ⟨x,hx,?_⟩
    exact (SubgroupLoops.inclusion_projection H G hHG x).symm
  have hEB : MeasurePreserving e ((OrbitSurface.area H).restrict B)
      ((OrbitSurface.area G).restrict (e '' B)) := by
    refine ⟨hE.measurable,?_⟩
    rw [← Measure.restrict_restrict_of_subset hY,← hE.map_eq,
      Measure.restrict_map hE.measurable heB.measurableSet,
      Measure.restrict_restrict (hE.measurable heB.measurableSet),hPre]
  have hQH := measured_cyclic_radial_band μ (OrbitSurface.area H) qH hμ a ha.measurable hRadμ A A₁
  rw [hBandμ] at hQH
  have hQG : MeasurePreserving qG ν ((OrbitSurface.area G).restrict (e '' B)) := by
    have hEq : e ∘ qH = qG := by funext x; exact SubgroupLoops.inclusion_projection H G hHG (p x)
    rw [← hEq]
    exact hEB.comp hQH
  have hSM : MeasurableSet S := measurableSet_Icc.prod measurableSet_Ico
  have hνS : ∀ᵐ x ∂ν, x ∈ S := by
    unfold ν literalPinchingBandArea S
    rw [Measure.prod_restrict]
    exact ae_restrict_mem hSM
  have hGInj : InjOn qG S := by
    intro x hx y hy hxy
    exact hSheet hx hy (hFibre _ (hInside (hSK hx)) _ (hInside (hSK hy)) hxy)
  have hGOn : ContinuousOn qG S :=
    (OrbitSurface.continuous_projection G).comp_continuousOn (hC.mono hSK)
  have hEmb : MeasurableEmbedding (fun x : S => qG x.val) := by
    refine ⟨fun x y h => Subtype.ext (hGInj x.property y.property h),
      hQG.measurable.comp measurable_subtype_coe,?_⟩
    intro Z hZ
    rw [show (fun x : S => qG x.val) = qG ∘ Subtype.val from rfl,image_comp]
    have hSet := (MeasurableEmbedding.subtype_coe hSM).measurableSet_image.mpr hZ
    exact hSet.image_of_continuousOn_injOn (hGOn.mono (Subtype.coe_image_subset S Z))
      (hGInj.mono (Subtype.coe_image_subset S Z))
  obtain ⟨L,hL,hRead,hOff⟩ := exists_measured_compact_band_operator ν (OrbitSurface.area G)
    (e '' B) heB.measurableSet qG hQG
  have hSN : S.Nonempty := ⟨(A,0),⟨le_rfl,hAA⟩,⟨le_rfl,zero_lt_one⟩⟩
  have hLAdj := measured_compact_band_adjoint_isometry ν (OrbitSurface.area G)
    (e '' B) heB.measurableSet qG hQG S hSN hνS hEmb L hRead
  exact ⟨e '' B,heB,hQG,L,hL,hLAdj,hRead,hOff⟩

end WP.V5.Spectral.SchulzeExact
