import Papers.WP.Proof.Geometry.ActualFiniteCutQuotientSurface

/-! The complete closed cut component uses the SAME ambient measure after
its genuine null geodesic boundary is removed. This supplies actual Lp
restriction without a chosen selector or a prescribed measurability field. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

variable (Delta : Subgroup SL(2, ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z ∈ cutOpen Delta F)

include hz

theorem actual_cut_domain_ae_interior :
    imageDomain (pieceGroup Delta F z) (pieceDomain Delta F z)
      =ᵐ[OrbitSurface.area (pieceGroup Delta F z)]
      componentOrbitImage Delta F z := by
  rw [componentOrbitImage_eq_domain_interior Delta F z hz]
  have hnot := (measure_eq_zero_iff_ae_notMem).mp (imageDomain_frontier_area_zero Delta F z hz)
  filter_upwards [hnot] with p hp
  apply propext
  constructor
  · intro hpC
    by_contra hpI
    exact hp ⟨subset_closure hpC, hpI⟩
  · intro hpI
    exact interior_subset hpI

theorem actual_closed_cut_measurePreserving :
    MeasurePreserving (closedPieceAmbientMap Delta F z)
      (canonicalArea (pieceGroup Delta F z) (pieceDomain Delta F z))
      ((OrbitSurface.area Delta).restrict (ambientComponentImage Delta F z)) := by
  refine ⟨(closedPieceAmbientMap_continuous Delta F z).measurable, ?_⟩
  change Measure.map (ambientMap Delta F z ∘ Subtype.val) _ = _
  rw [← Measure.map_map (ambientMap_continuous Delta F z).measurable measurable_subtype_coe,
    canonicalArea_map _ _ (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z),
    Measure.restrict_congr_set (actual_cut_domain_ae_interior Delta F z hz)]
  exact (ambientMap_measurePreserving_interior Delta F z).map_eq

theorem actual_closed_cut_memLp {p : ℝ≥0∞} {u : OrbitSurface Delta → ℂ}
    (hu : MemLp u p (OrbitSurface.area Delta)) :
    MemLp (u ∘ closedPieceAmbientMap Delta F z) p
      (canonicalArea (pieceGroup Delta F z) (pieceDomain Delta F z)) :=
  (hu.mono_measure Measure.restrict_le_self).comp_measurePreserving
    (actual_closed_cut_measurePreserving Delta F z hz)

theorem actual_closed_cut_lintegral (f : OrbitSurface Delta → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, f (closedPieceAmbientMap Delta F z x)
      ∂canonicalArea (pieceGroup Delta F z) (pieceDomain Delta F z)) =
      ∫⁻ x in ambientComponentImage Delta F z, f x ∂OrbitSurface.area Delta :=
  (actual_closed_cut_measurePreserving Delta F z hz).lintegral_comp hf

end WP.V5.Stage1.FermiCollar
