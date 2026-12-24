import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicRadialCoordinate
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPhysicalBandArea
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMarkedPositivePeriodHilbert
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEmbeddedCyclicBand

/-! The literal positive cylinder and unit cusp admit the same retained
band coordinate interface, with their actual active parts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Axial AxisClassification
open WP.V5.Task2.CriticalMoving

/-- The actual complete cyclic chart and its selected literal angular
cell give the reference and retained physical measures. -/
structure ActualCyclicAreaData (H : Subgroup SL(2, ℝ))
    [DiscreteTopology H] [IsCancelSMul H ℍ] (p : ℝ × ℝ → ℍ) (U : Set ℝ) where
  activeMeasurable : MeasurableSet U
  activeContainsPositive : Ioi (0 : ℝ) ⊆ U
  chartContinuous : ContinuousOn p (U ×ˢ univ)
  radial : OrbitSurface H → ℝ
  continuousRadial : Continuous radial
  radialRead : ∀ x : ℝ × ℝ, x.1 ∈ U → radial (OrbitSurface.projection H (p x)) = x.1
  periodInjective : InjOn (OrbitSurface.projection H ∘ p) (U ×ˢ Ico 0 1)
  periodCover : (OrbitSurface.projection H ∘ p) '' (U ×ˢ Ico 0 1) = univ
  periodMeasure : MeasurePreserving (OrbitSurface.projection H ∘ p)
    (literalPinchingFullArea.restrict (U ×ˢ univ)) (OrbitSurface.area H)
  bandMeasure : ∀ A B : ℝ, 0 < A →
    (literalPinchingFullArea.restrict (U ×ˢ univ)).restrict (Icc A B ×ˢ (univ : Set ℝ)) =
      literalPinchingBandArea A B

/-- Both positive waist sides have the actual complete signed geometry. -/
theorem exists_actual_positive_marked_cyclic_area_data (s : ℝ) (hs : 0 < s)
    [DiscreteTopology (Subgroup.zpowers (literalPinchingMarkedWord s))]
    [IsCancelSMul (Subgroup.zpowers (literalPinchingMarkedWord s)) ℍ] :
    Nonempty (ActualCyclicAreaData (Subgroup.zpowers (literalPinchingMarkedWord s))
      (fun x => literalPositivePinchingPoint s hs x.1 x.2) univ) := by
  let E : (ℝ × ℝ) ≃ₜ ℍ := (pinchingAreaHomeomorph s hs.ne').symm.trans
    ((physicalFermiHomeomorph s hs.ne').trans
      (Homeomorph.smul (literalPositivePinchingFermiFrame s hs)))
  obtain ⟨r,hC,hR⟩ := exists_actual_positive_marked_cyclic_radial s hs
  obtain ⟨hI,hS,hM⟩ := actual_literal_positive_pinching_cyclic_area s hs
  have hArea : (volume : Measure (ℝ × ℝ)).restrict cyclicFullFermiCell = literalPinchingFullArea := by
    unfold cyclicFullFermiCell literalPinchingFullArea
    change ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ico 0 1) = _
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [hArea] at hM
  refine ⟨⟨MeasurableSet.univ,subset_univ _,E.continuous.continuousOn,r,hC,
    fun x _ => hR x.1 x.2,hI,hS,?_,?_⟩⟩
  · rw [univ_prod_univ,Measure.restrict_univ]
    exact hM
  · intro A B _
    rw [univ_prod_univ,Measure.restrict_univ,literal_pinching_full_area_restrict_band]

/-- The genuine width-one model has the same retained band and its
actual positive active half-period. -/
theorem exists_actual_width_one_cyclic_area_data (g P : SL(2, ℝ))
    (hForm : inFrame P g = unipotent 1 ∨ inFrame P g = -unipotent 1)
    [DiscreteTopology (Subgroup.zpowers g)] [IsCancelSMul (Subgroup.zpowers g) ℍ] :
    Nonempty (ActualCyclicAreaData (Subgroup.zpowers g)
      (fun x => P • UpperHalfPlane.ofComplex ⟨x.2,x.1⁻¹⟩) (Ioi 0)) := by
  let H := Subgroup.zpowers g
  let p (x : ℝ × ℝ) := P • UpperHalfPlane.ofComplex ⟨x.2,x.1⁻¹⟩
  obtain ⟨r,hC,_,hR⟩ := exists_actual_width_one_cyclic_radial g P hForm
  obtain ⟨hqC,hI,hS,hM⟩ := actual_width_one_period_geometry g P hForm
  have hChart : ContinuousOn p (Ioi 0 ×ˢ (univ : Set ℝ)) := by
    have hA : ContinuousOn (fun x : ℝ × ℝ => x.1⁻¹) (Ioi 0 ×ˢ univ) :=
      continuous_fst.continuousOn.inv₀ (fun x hx => (show 0 < x.1 from hx.1).ne')
    have hZ : ContinuousOn (fun x : ℝ × ℝ => (⟨x.2,x.1⁻¹⟩ : ℂ)) (Ioi 0 ×ˢ univ) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (continuous_snd.continuousOn.prodMk hA)
    have hOf : ContinuousOn UpperHalfPlane.ofComplex UpperHalfPlane.upperHalfPlaneSet := by
      intro z hz
      exact (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) hz).continuousAt.continuousWithinAt
    exact (Homeomorph.smul P).continuous.comp_continuousOn
      (hOf.comp hZ (fun x hx => by change 0 < x.1⁻¹; exact inv_pos.mpr hx.1))
  have hArea : literalPinchingFullArea.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
      fixedPositiveCuspPeriodArea := by
    unfold literalPinchingFullArea fixedPositiveCuspPeriodArea
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  refine ⟨⟨measurableSet_Ioi,subset_rfl,hChart,r,hC,fun x hx => hR x.1 x.2 hx,hI,hS,?_,?_⟩⟩
  · exact hArea ▸ hM
  · intro A B hA
    rw [hArea,literal_pinching_open_area_restrict_band A B hA]

/-- A genuine common compact transition contained in the current end
produces its exact measured contractive restriction and isometric adjoint. -/
theorem ActualCyclicAreaData.exists_band_restriction
    {H G : Subgroup SL(2, ℝ)} [DiscreteTopology H] [IsCancelSMul H ℍ]
    [DiscreteTopology G] [IsCancelSMul G ℍ] {p : ℝ × ℝ → ℍ} {U : Set ℝ}
    (P : ActualCyclicAreaData H p U) (hHG : H ≤ G) (A B : ℝ) (hA : 0 < A) (hAB : A ≤ B)
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (hIn : MapsTo p (Icc A B ×ˢ Icc 0 1) V) :
    let ν := literalPinchingBandArea A B
    let q := OrbitSurface.projection G ∘ p
    ∃ C : Set (OrbitSurface G), IsCompact C ∧ MeasurePreserving q ν ((OrbitSurface.area G).restrict C) ∧
      ∃ L : ActualPDE.L2Space G →L[ℂ] Lp ℂ 2 ν,
        ‖L‖ ≤ 1 ∧ Isometry L.adjoint ∧
        (∀ f : ActualPDE.L2Space G, L f =ᵐ[ν] f ∘ q) ∧
        ∀ g : Lp ℂ 2 ν, ∀ᵐ x ∂(OrbitSurface.area G), x ∉ C → L.adjoint g x = 0 := by
  dsimp only
  have hBand : Icc A B ⊆ U := fun _ hx => P.activeContainsPositive (hA.trans_le hx.1)
  have hC : ContinuousOn p (Icc A B ×ˢ Icc 0 1) :=
    P.chartContinuous.mono (prod_mono hBand (subset_univ _))
  have hR : ∀ y ∈ Icc A B ×ˢ Icc 0 1, P.radial (OrbitSurface.projection H (p y)) = y.1 :=
    fun y hy => P.radialRead y (hBand hy.1)
  have hCover (x : OrbitSurface H) (hx : P.radial x ∈ Icc A B) :
      ∃ y ∈ Icc A B ×ˢ Ico 0 1, OrbitSurface.projection H (p y) = x := by
    obtain ⟨y,hy,he⟩ : x ∈ (OrbitSurface.projection H ∘ p) '' (U ×ˢ Ico 0 1) := by
      rw [P.periodCover]
      exact mem_univ _
    change OrbitSurface.projection H (p y) = x at he
    have hh := P.radialRead y hy.1
    rw [he] at hh
    exact ⟨y,⟨hh ▸ hx,hy.2⟩,he⟩
  have hM : ∀ᵐ y ∂literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ)),
      P.radial (OrbitSurface.projection H (p y)) = y.1 :=
    (ae_restrict_mem (P.activeMeasurable.prod MeasurableSet.univ)).mono (fun y hy => P.radialRead y hy.1)
  exact exists_actual_embedded_cyclic_band H G hHG V hV hSat hFibre P.radial P.continuousRadial
    A B hAB p hC hIn hCover hR (P.periodInjective.mono (prod_mono hBand subset_rfl))
    _ P.periodMeasure hM (P.bandMeasure A B hA)

end WP.V5.Spectral.SchulzeExact
