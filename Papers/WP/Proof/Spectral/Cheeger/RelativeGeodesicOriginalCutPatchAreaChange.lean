import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAmbientAreaDensity
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFluxCoordinateChange
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalPlacement

/-! The local oriented Poincaré density difference is exactly the
weighted change of the actual original cut area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Function MeasureTheory Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Original area on a measurable original carrier is identified with
ambient quotient area on the image of each original set. -/
theorem integral_canonical_area_eq_actual_orbit_image
    (hMeas : MeasurableSet (imageDomain Γ C)) (S : Set (Space Γ C))
    (w : OrbitSurface Γ → ℝ) :
    (∫ x in S, w x.val ∂(canonicalArea Γ C)) =
      ∫ x in (Subtype.val '' S), w x ∂(OrbitSurface.area Γ) := by
  let v : Space Γ C → OrbitSurface Γ := Subtype.val
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe hMeas
  have hm : MeasurePreserving v (canonicalArea Γ C) ((OrbitSurface.area Γ).restrict (imageDomain Γ C)) :=
    ⟨hv.measurable,by
      change ((OrbitSurface.area Γ).comap v).map v = _
      rw [hv.map_comap]
      change (OrbitSurface.area Γ).restrict (range (Subtype.val : Space Γ C → OrbitSurface Γ)) = _
      rw [Subtype.range_coe]⟩
  have hr := hm.setIntegral_image_emb hv w S
  have hSub : v '' S ⊆ imageDomain Γ C := by
    intro x hx
    obtain ⟨z,_,he⟩ := hx
    change z.val = x at he
    exact he ▸ z.property
  rw [Measure.restrict_restrict_of_subset hSub] at hr
  exact hr.symm

/-- On an actual injective chart the localized change of the original
cut area, with a transported observation, is the explicit signed
density difference on the original parameters. -/
theorem CompactCutIsotopy.actual_original_cut_patch_area_change
    (A : CompactCutIsotopy Γ C) (hMeas : MeasurableSet (imageDomain Γ C))
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hProj : ∀ t (z : ℍ), OrbitSurface.projection Γ (L (t,(z.re,Real.log z.im))) =
      A.map t (OrbitSurface.projection Γ z))
    (hZero : ∀ z : ℍ, L (0,(z.re,Real.log z.im)) = z)
    (hDeck : ∀ (a : Γ) (t : ℝ) (z : ℍ), L (t,((a • z).re,Real.log (a • z).im)) =
      a • L (t,(z.re,Real.log z.im)))
    (S K : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hK : IsCompact K) (hSK : S ⊆ K)
    (hPatch : Set.InjOn (OrbitSurface.projection Γ ∘ originalLogHeightChart.symm) S)
    (hSub : (OrbitSurface.projection Γ ∘ originalLogHeightChart.symm) '' S ⊆ imageDomain Γ C)
    (w : OrbitSurface Γ → ℝ) (hw : Continuous w) :
    let φ := OrbitSurface.projection Γ ∘ originalLogHeightChart.symm
    let D : Set (Space Γ C) := Subtype.val ⁻¹' (φ '' S)
    let x (z : ℝ × (ℝ × ℝ)) := (L z).re
    let y (z : ℝ × (ℝ × ℝ)) := (L z).im
    let J := poincarePullbackDensity x y (0,(1,0)) (0,(0,1))
    (∫ z in A.imageSide D, w ((A.map 1).symm z.val) ∂(canonicalArea Γ C)) -
      (∫ z in D, w z.val ∂(canonicalArea Γ C)) =
        ∫ p in S, w (φ p) * (J (1,p) - J (0,p)) := by
  let φ := OrbitSurface.projection Γ ∘ originalLogHeightChart.symm
  let D : Set (Space Γ C) := Subtype.val ⁻¹' (φ '' S)
  let x (z : ℝ × (ℝ × ℝ)) := (L z).re
  let y (z : ℝ × (ℝ × ℝ)) := (L z).im
  let J := poincarePullbackDensity x y (0,(1,0)) (0,(0,1))
  have hD : Subtype.val '' D = φ '' S := by
    apply image_preimage_eq_of_subset
    simpa only [Subtype.range_coe] using hSub
  have hMoved : Subtype.val '' A.imageSide D = A.map 1 '' (φ '' S) := by
    rw [A.imageSide_eq,hD.symm,image_image,image_image]
    congr 1
  have hφ : Continuous φ :=
    (OrbitSurface.continuous_projection Γ).comp originalLogHeightChart.symm.continuous
  have hW' : Continuous (w ∘ (A.map 1).symm) := hw.comp (A.map 1).symm.continuous
  have hΩ (t : ℝ) : Continuous (fun p : ℝ × ℝ => J (t,p)) := by
    have hx : ContDiff ℝ 1 x := (Complex.reCLM.contDiff.comp hL).of_le (by simp)
    have hy : ContDiff ℝ 1 y := (Complex.imCLM.contDiff.comp hL).of_le (by simp)
    have hD (u : ℝ × (ℝ × ℝ)) :
        Continuous (fun p : ℝ × ℝ => fderiv ℝ x (t,p) u) ∧
          Continuous (fun p : ℝ × ℝ => fderiv ℝ y (t,p) u) :=
      ⟨((hx.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const,
      ((hy.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const⟩
    exact (((hD (0,(1,0))).1.mul (hD (0,(0,1))).2).sub
      ((hD (0,(0,1))).1.mul (hD (0,(1,0))).2)).div
      ((hy.continuous.comp (continuous_const.prodMk continuous_id)).pow 2)
      (fun p => pow_ne_zero 2 (L (t,p)).im_ne_zero)
  have hIntegrable (t : ℝ) : IntegrableOn (fun p => J (t,p) * w (φ p)) S :=
    (((hΩ t).mul (hw.comp hφ)).continuousOn.integrableOn_compact hK).mono_set hSK
  change (∫ z in A.imageSide D, (w ∘ (A.map 1).symm) z.val ∂(canonicalArea Γ C)) -
      (∫ z in D, w z.val ∂(canonicalArea Γ C)) = _
  rw [integral_canonical_area_eq_actual_orbit_image hMeas (A.imageSide D) (w ∘ (A.map 1).symm),
    integral_canonical_area_eq_actual_orbit_image hMeas D w,hMoved,hD]
  have hZ : A.map 0 '' (φ '' S) = φ '' S := by
    rw [A.start]
    exact image_id _
  have hI0 := A.integral_actual_ambient_quotient_patch L hL hProj hZero hDeck 0 S hS hPatch w hw.stronglyMeasurable
  change (∫ p in A.map 0 '' (φ '' S), w p ∂(OrbitSurface.area Γ)) = _ at hI0
  rw [hZ] at hI0
  have hI1 := A.integral_actual_ambient_quotient_patch L hL hProj hZero hDeck 1 S hS hPatch
      (w ∘ (A.map 1).symm) hW'.stronglyMeasurable
  change (∫ p in A.map 1 '' (φ '' S), (w ∘ (A.map 1).symm) p ∂(OrbitSurface.area Γ)) = _ at hI1
  rw [hI1,hI0]
  have hStart (p : ℝ × ℝ) : A.map 0 (φ p) = φ p := by rw [A.start,Homeomorph.refl_apply]; rfl
  change ((∫ p in S, J (1,p) * w ((A.map 1).symm (A.map 1 (φ p)))) -
    ∫ p in S, J (0,p) * w (A.map 0 (φ p))) =
    ∫ p in S, w (φ p) * (J (1,p) - J (0,p))
  simp_rw [(A.map 1).symm_apply_apply,hStart]
  rw [← integral_sub (hIntegrable 1) (hIntegrable 0)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)

end WP.Spectral.RelativeGeodesic
