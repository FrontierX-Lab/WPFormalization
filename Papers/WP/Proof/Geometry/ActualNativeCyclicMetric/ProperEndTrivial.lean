import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndTopology
import Papers.WP.Proof.Geometry.CyclicCoordinateArea

/-! The actual trivial-group quotient retains the whole Poincare plane.
A noncompact closed region with a compact frontier there has infinite area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.CyclicMetric

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

theorem trivial_cyclic_noncompact_region_area_top
    (H : Subgroup SL(2,ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ] (hH : H = ⊥)
    {A : Set (OrbitSurface H)} (hA : IsClosed A)
    (hFront : IsCompact (frontier A)) (hN : ¬ IsCompact A) :
    OrbitSurface.area H A = ⊤ := by
  let π := OrbitSurface.projection H
  have hInj : Function.Injective π := by
    intro z w he
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff H z w).mp he
    have h1 : (g : SL(2,ℝ))=1 := Subgroup.mem_bot.mp
      ((congrArg (fun K : Subgroup SL(2,ℝ) => (g : SL(2,ℝ)) ∈ K) hH).mp g.property)
    change (g : SL(2,ℝ)) • z = w at hg
    simpa only [h1,one_smul] using hg
  let p : ℍ ≃ₜ OrbitSurface H :=
    (isHomeomorph_iff_isQuotientMap_injective.mpr
      ⟨(OrbitSurface.isOpenQuotientMap_projection H).isQuotientMap,hInj⟩).homeomorph π
  let e := p.symm.trans planeCoordinates
  have hE : IsClosed (e '' A) := e.isClosedMap _ hA
  have hF : IsCompact (frontier (e '' A)) := e.image_frontier A ▸ hFront.image e.continuous
  have hNo : ¬IsCompact (e '' A) := fun h => hN (e.isEmbedding.isCompact_iff.mpr h)
  have hMass (B : Set (ℝ×ℝ)) (hB : MeasurableSet B)
      (hV : volume B = ⊤) (hS : B ⊆ e '' A) : OrbitSurface.area H A = ⊤ := by
    let T := planeCoordinates.symm '' B
    have hT : MeasurableSet T := planeCoordinates.symm.measurableEmbedding.measurableSet_image.mpr hB
    have hI : π '' T ⊆ A := by
      rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
      obtain ⟨v,hv,he⟩ := hS hq
      have he' : π (planeCoordinates.symm q) = v := by
        change e.symm q=v
        rw [←he,e.symm_apply_apply]
      exact he'.symm ▸ hv
    have ha := measure_mono (μ := OrbitSurface.area H) hI
    rw [OrbitSurface.area_image H hT hInj.injOn,volume_image_planeCoordinates_symm hB,hV] at ha
    exact top_le_iff.mp ha
  have hProd (B C : Set ℝ) (hB : (volume : Measure ℝ) B = ⊤)
      (hC : (volume : Measure ℝ) C = ⊤) : volume (B ×ˢ C) = ⊤ := by
    change (volume.prod volume) (B ×ˢ C) = ⊤
    simp only [Measure.prod_prod,hB,hC,ENNReal.top_mul_top]
  obtain ⟨R,_,hPos | hNeg | hTop | hBottom⟩ := compact_frontier_contains_planar_halfplane hE hF hNo
  · exact hMass _ (measurableSet_Ioi.prod MeasurableSet.univ)
      (hProd _ _ Real.volume_Ioi Real.volume_univ) hPos
  · exact hMass _ (measurableSet_Iio.prod MeasurableSet.univ)
      (hProd _ _ Real.volume_Iio Real.volume_univ) hNeg
  · exact hMass _ (MeasurableSet.univ.prod measurableSet_Ioi)
      (hProd _ _ Real.volume_univ Real.volume_Ioi) hTop
  · exact hMass _ (MeasurableSet.univ.prod measurableSet_Iio)
      (hProd _ _ Real.volume_univ Real.volume_Iio) hBottom

end WP.V5.Stage1.CyclicMetric
