import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FibrewiseCoordinateVolume

/-! A branch of an elementary pants move can be measured in its two
common length coordinates. Equality of the reciprocal fibre Jacobians
gives equality of the actual pushed-forward coordinate measures. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Function MeasureTheory
open scoped ENNReal

namespace WP.V5.BoundaryRelabelProposal

variable {X : Type*} [MeasurableSpace X]

abbrev swapLastReal : ((X × ℝ) × ℝ) ≃ᵐ ((X × ℝ) × ℝ) :=
  (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodComm)).trans
      MeasurableEquiv.prodAssoc.symm

theorem measurePreserving_swapLastReal (μ : Measure X) [SFinite μ] :
    MeasurePreserving (swapLastReal (X := X)) ((μ.prod volume).prod volume)
      ((μ.prod volume).prod volume) := by
  let A := (MeasurableEquiv.prodAssoc : (X × ℝ) × ℝ ≃ᵐ X × ℝ × ℝ)
  have hA := measurePreserving_prodAssoc μ (volume : Measure ℝ) (volume : Measure ℝ)
  have hSw : MeasurePreserving (((MeasurableEquiv.refl X).prodCongr
      (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ))) (μ.prod (volume.prod volume))
      (μ.prod (volume.prod volume)) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  exact (hA.symm A).comp (hSw.comp hA)

private theorem map_restricted_density_measurable_equiv {Y : Type*} [MeasurableSpace Y]
    (E : Y ≃ᵐ Y) (μ : Measure Y) (hμ : MeasurePreserving E μ μ)
    (V : Set Y) (hV : MeasurableSet V) (w : Y → ℝ≥0∞) (hw : Measurable w) :
    Measure.map E ((μ.restrict (E ⁻¹' V)).withDensity (w ∘ E)) = (μ.restrict V).withDensity w := by
  have hMap : MeasurePreserving E (μ.restrict (E ⁻¹' V)) (μ.restrict V) := by
    refine ⟨E.measurable,?_⟩
    rw [← Measure.restrict_map E.measurable hV,hμ.map_eq]
  apply Measure.ext
  intro W hW
  rw [Measure.map_apply E.measurable hW,withDensity_apply _ (E.measurable hW),
    withDensity_apply _ hW,← lintegral_indicator hW,← lintegral_indicator (E.measurable hW)]
  have hφ : Measurable (W.indicator w) := hw.indicator hW
  rw [← hMap.lintegral_comp hφ]
  apply lintegral_congr
  intro y
  by_cases hy : E y ∈ W
  · have hy' : y ∈ E ⁻¹' W := hy
    rw [indicator_of_mem hy',indicator_of_mem hy]
    rfl
  · have hy' : y ∉ E ⁻¹' W := hy
    rw [indicator_of_notMem hy',indicator_of_notMem hy]

/-- The first map keeps the first cuff length, the second keeps the
second cuff length, and both take the identical other coordinates
as fixed. A common measurable absolute derivative identifies the
unweighted physical coordinate measures in their shared length chart. -/
theorem common_length_coordinate_pushforward_eq
    (μ : Measure X) [SFinite μ] (f₀ f₁ d₀ d₁ : X × ℝ → ℝ → ℝ)
    (U₀ U₁ V : Set ((X × ℝ) × ℝ))
    (hU₀ : MeasurableSet U₀) (hU₁ : MeasurableSet U₁) (hV : MeasurableSet V)
    (hImg₀ : (fun p : (X × ℝ) × ℝ => (p.1,f₀ p.1 p.2)) '' U₀ = V)
    (hImg₁ : (fun p : (X × ℝ) × ℝ => (p.1,f₁ p.1 p.2)) '' U₁ = swapLastReal ⁻¹' V)
    (hF₀ : Measurable (fun p : (X × ℝ) × ℝ => (p.1,f₀ p.1 p.2)))
    (hF₁ : Measurable (fun p : (X × ℝ) × ℝ => (p.1,f₁ p.1 p.2)))
    (hd₀ : Measurable (fun p : (X × ℝ) × ℝ => d₀ p.1 p.2))
    (hd₁ : Measurable (fun p : (X × ℝ) × ℝ => d₁ p.1 p.2))
    (hD₀ : ∀ x t, (x,t) ∈ U₀ → HasDerivWithinAt (f₀ x) (d₀ x t) (Prod.mk x ⁻¹' U₀) t)
    (hD₁ : ∀ x t, (x,t) ∈ U₁ → HasDerivWithinAt (f₁ x) (d₁ x t) (Prod.mk x ⁻¹' U₁) t)
    (hInj₀ : ∀ x, InjOn (f₀ x) (Prod.mk x ⁻¹' U₀))
    (hInj₁ : ∀ x, InjOn (f₁ x) (Prod.mk x ⁻¹' U₁))
    (J : (X × ℝ) × ℝ → ℝ≥0∞) (hJM : Measurable J)
    (hJ₀ : ∀ p ∈ U₀, J (p.1,f₀ p.1 p.2) = ENNReal.ofReal |d₀ p.1 p.2|)
    (hJ₁ : ∀ p ∈ U₁, J (swapLastReal (p.1,f₁ p.1 p.2)) = ENNReal.ofReal |d₁ p.1 p.2|)
    (hNZ₀ : ∀ p ∈ U₀, d₀ p.1 p.2 ≠ 0)
    (hNZ₁ : ∀ p ∈ U₁, d₁ p.1 p.2 ≠ 0) :
    Measure.map (fun p : (X × ℝ) × ℝ => (p.1,f₀ p.1 p.2))
      (((μ.prod volume).prod volume).restrict U₀) =
    Measure.map (fun p : (X × ℝ) × ℝ => swapLastReal (p.1,f₁ p.1 p.2))
      (((μ.prod volume).prod volume).restrict U₁) := by
  let E := (swapLastReal : ((X × ℝ) × ℝ) ≃ᵐ ((X × ℝ) × ℝ))
  let μ₁ := μ.prod (volume : Measure ℝ)
  let ν := μ₁.prod (volume : Measure ℝ)
  have hBase := measurePreserving_swapLastReal μ
  have h₀ := map_fibrewise_reciprocal_coordinate_density μ₁ f₀ d₀ U₀ V hU₀ hV
    hImg₀ hF₀ hd₀ hD₀ hInj₀ J hJM hJ₀ hNZ₀
  have h₁ := map_fibrewise_reciprocal_coordinate_density μ₁ f₁ d₁ U₁ (E ⁻¹' V) hU₁
    (E.measurable hV) hImg₁ hF₁ hd₁ hD₁ hInj₁ (J ∘ E) (hJM.comp E.measurable) hJ₁ hNZ₁
  rw [h₀]
  change _ = Measure.map (E ∘ (fun p : (X × ℝ) × ℝ => (p.1,f₁ p.1 p.2))) (ν.restrict U₁)
  rw [← Measure.map_map E.measurable hF₁,h₁]
  exact (map_restricted_density_measurable_equiv E ν hBase V hV _
    hJM.inv).symm

#print axioms common_length_coordinate_pushforward_eq

end WP.V5.BoundaryRelabelProposal
