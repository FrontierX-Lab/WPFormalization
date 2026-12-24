import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingSignedCyclicChart
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingFixedModelArea

/-! The moving signed lift used by the physical Green kernel transports
the actual cyclic quotient area to the same fixed signed period cell. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar WP.Geometry.HyperbolicModel

private def signedLiteralPhysicalFermi (s : ℝ) (hs : 0 < s) : (ℝ × ℝ) ≃ₜ ℍ :=
  (physicalFermiHomeomorph s hs.ne').trans
    (Homeomorph.smul (literalPositivePinchingFermiFrame s hs))

/-- The original complete positive-waist cyclic factor uses exactly
`da dθ` on its literal signed period cell. -/
theorem actual_literal_positive_pinching_cyclic_area (s : ℝ) (hs : 0 < s)
    [DiscreteTopology (Subgroup.zpowers (literalPinchingMarkedWord s))]
    [IsCancelSMul (Subgroup.zpowers (literalPinchingMarkedWord s)) ℍ] :
    let H := Subgroup.zpowers (literalPinchingMarkedWord s)
    let P (p : ℝ × ℝ) := OrbitSurface.projection H (literalPositivePinchingPoint s hs p.1 p.2)
    InjOn P cyclicFullFermiCell ∧ P '' cyclicFullFermiCell = univ ∧
      MeasurePreserving P ((volume : Measure (ℝ × ℝ)).restrict cyclicFullFermiCell)
        (OrbitSurface.area H) := by
  let g := literalPinchingMarkedWord s
  let H := Subgroup.zpowers g
  let L : (ℝ × ℝ) ≃ₜ ℍ := signedLiteralPhysicalFermi s hs
  let E : (ℝ × ℝ) ≃ₜ ℍ := (pinchingAreaHomeomorph s hs.ne').symm.trans L
  let C := cyclicFullFermiCell
  let q := OrbitSurface.projection H
  let U := E '' C
  have hE (p : ℝ × ℝ) : E p = literalPositivePinchingPoint s hs p.1 p.2 := rfl
  have hC : MeasurableSet C := MeasurableSet.univ.prod measurableSet_Ico
  have hU : MeasurableSet U := E.measurableEmbedding.measurableSet_image.mpr hC
  have hPow (n : ℤ) (p : ℝ × ℝ) : (g⁻¹)^n • E p = E (p.1,p.2+n) := by
    simp only [hE]
    exact literal_positive_pinching_deck_zpow s hs p.1 p.2 n
  have hQ : InjOn q U := by
    rintro x ⟨p,hp,rfl⟩ y ⟨v,hv,rfl⟩ h
    obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff H _ _).mp h
    have hγ' : (γ : SL(2, ℝ)) ∈ Subgroup.zpowers g⁻¹ := by
      rw [Subgroup.zpowers_inv]
      exact γ.property
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hγ'
    change (γ : SL(2, ℝ)) • E p = E v at hγ
    rw [← hn,hPow] at hγ
    have h' := congrArg Prod.snd (E.injective hγ)
    change p.2 + (n : ℝ) = v.2 at h'
    have hl : (-1 : ℝ) < n := by linarith only [hp.2.2,hv.2.1,h']
    have hh : (n : ℝ) < 1 := by linarith only [hp.2.1,hv.2.2,h']
    have hlo : (-1 : ℤ) < n := by exact_mod_cast hl
    have hhi : n < (1 : ℤ) := by exact_mod_cast hh
    have h0 : n = 0 := by omega
    rw [h0,Int.cast_zero,add_zero] at hγ
    exact hγ
  have hSurj : q '' U = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective H y
    let p := E.symm z
    let k := (p.1,Int.fract p.2)
    let n := Int.floor p.2
    let γ : H := ⟨(g⁻¹)^(-n),by
      change (g⁻¹)^(-n) ∈ Subgroup.zpowers g
      rw [← Subgroup.zpowers_inv (g := g)]
      exact Subgroup.mem_zpowers_iff.mpr ⟨-n,rfl⟩⟩
    have hk : k ∈ C := ⟨mem_univ _,Int.fract_nonneg _,Int.fract_lt_one _⟩
    have hk' : γ • z = E k := by
      change (g⁻¹)^(-n) • z = E k
      rw [← E.apply_symm_apply z,hPow]
      simp only [k,p,n,Int.fract,Int.cast_neg,sub_eq_add_neg]
    refine ⟨E k,⟨k,hk,rfl⟩,(OrbitSurface.projection_eq_iff H _ _).mpr ⟨γ⁻¹,?_⟩⟩
    rw [← hk',inv_smul_smul]
  have hMeasure := (measurePreserving_smul
    (Matrix.SpecialLinearGroup.mapGL ℝ (literalPositivePinchingFermiFrame s hs)) volume).comp
    (physicalFermiHomeomorph_measurePreserving s hs)
  have hMeasureL : MeasurePreserving L (physicalFermiArea s) volume := hMeasure
  let M := (pinchingAreaHomeomorph s hs.ne').toMeasurableEquiv
  have hMeasureM : MeasurePreserving M ((physicalFermiArea s).restrict C)
      ((volume : Measure (ℝ × ℝ)).restrict C) := physical_cyclic_fermi_area_to_fixed s hs
  have hMeasureE :
      MeasurePreserving E ((volume : Measure (ℝ × ℝ)).restrict C) (volume.restrict U) := by
    refine ⟨E.continuous.measurable,?_⟩
    have hMap := L.measurableEmbedding.restrict_map (physicalFermiArea s) U
    rw [hMeasureL.map_eq,show L ⁻¹' U = M.symm '' C from by
      ext p
      change L p ∈ E '' C ↔ _
      simp only [mem_image]
      constructor
      · rintro ⟨v,hv,hv'⟩
        exact ⟨v,hv,L.injective hv'⟩
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v,hv,rfl⟩] at hMap
    have hPre : M.symm '' C = C := by
      ext p
      change p ∈ (pinchingAreaHomeomorph s hs.ne').symm '' C ↔ p ∈ C
      rw [(pinchingAreaHomeomorph s hs.ne').symm.image_eq_preimage_symm]
      rfl
    change Measure.map (L ∘ M.symm) _ = _
    rw [hPre] at hMap
    rw [← Measure.map_map hMeasureL.measurable M.symm.measurable,
      (MeasurePreserving.symm M hMeasureM).map_eq]
    exact hMap.symm
  have hMeasureQ := OrbitSurface.measurePreserving_projection_area_restrict H hU hQ
  rw [hSurj,Measure.restrict_univ] at hMeasureQ
  change InjOn (q ∘ E) C ∧ (q ∘ E) '' C = univ ∧ _
  exact ⟨hQ.comp E.injective.injOn (mapsTo_image E C),
    by rw [image_comp,hSurj],hMeasureQ.comp hMeasureE⟩

end WP.V5.Spectral.SchulzeExact
