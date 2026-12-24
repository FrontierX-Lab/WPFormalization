import Papers.WP.Proof.Geometry.ActualTrimmedPieceIdentification.ActualTrimmedPieceArea
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualCutFormEnergy

/-! Exact smooth ambient gradient density on the SAME actual trimmed caller,
with its true canonical area and the original whole-point inclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.TrimmedGradientPartition
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ)

/-- The actual trimmed canonical area is integrated on its literal FD,
keeping the SAME original ambient quotient map. -/
theorem actual_trimmed_density_integral (f : OrbitSurface Gamma→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q,f (closedPieceAmbientMap Gamma F z (actualTrimmedPieceInclusion Gamma F z b q))
      ∂canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b))=
      ∫⁻ x in OrbitSurface.fundamentalDomain (pieceGroup Gamma F z)∩
        actualTrimmedPieceDomain Gamma F z b,f (OrbitSurface.projection Gamma x) ∂volume := by
  let Delta := pieceGroup Gamma F z
  let C := actualTrimmedPieceDomain Gamma F z b
  have hm := hf.comp (ambientMap_continuous Gamma F z).measurable
  change (∫⁻ q,f (ambientMap Gamma F z q.val)∂canonicalArea Delta C)=_
  calc
    _=∫⁻ q in imageDomain Delta C,f (ambientMap Gamma F z q)∂OrbitSurface.area Delta := by
      rw [←canonicalArea_map Delta C (actualTrimmedPieceDomain_invariant Gamma F z b)
        (actualTrimmedPieceDomain_closed Gamma F z b)]
      exact (lintegral_map hm measurable_subtype_coe).symm
    _=_ := by
      rw [OrbitSurface.area,OrbitSurface.areaFrom,
        setLIntegral_map (f:=fun q=>f (ambientMap Gamma F z q))
          (imageDomain_closed Delta C (actualTrimmedPieceDomain_invariant Gamma F z b)
            (actualTrimmedPieceDomain_closed Gamma F z b)).measurableSet hm
          (OrbitSurface.measurable_projection Delta),
        preimage_imageDomain Delta C (actualTrimmedPieceDomain_invariant Gamma F z b),
        Measure.restrict_restrict (actualTrimmedPieceDomain_closed Gamma F z b).measurableSet]
      dsimp only [Delta]
      simp only [ambientMap_project,inter_comm]

/-- The real pointwise derivative density gives EXACTLY the SAME trimmed
weak-gradient energy; the old masked measure is the genuine MP image. -/
theorem actual_trimmed_gradient_energy_eq_original_mask (u : OrbitSurface Gamma→ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Gamma u) UpperHalfPlane.upperHalfPlaneSet) :
    domainGradientEnergy (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
      (fun p=>fderiv ℝ (planeLift Gamma u) p (1,0))
      (fun p=>fderiv ℝ (planeLift Gamma u) p (0,1))=
      ∫⁻ q,ENNReal.ofReal (complexSurfaceGradientDensity Gamma u hu
        (closedPieceAmbientMap Gamma F z q))
        ∂(canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)).restrict
          ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b) := by
  let f := fun q=>ENNReal.ofReal (complexSurfaceGradientDensity Gamma u hu q)
  have hf : Measurable f := (continuous_complexSurfaceGradientDensity Gamma u hu).measurable.ennreal_ofReal
  have hm : Measurable (f ∘ closedPieceAmbientMap Gamma F z) :=
    hf.comp (closedPieceAmbientMap_continuous Gamma F z).measurable
  change _=∫⁻ q,(f ∘ closedPieceAmbientMap Gamma F z) q
    ∂(canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)).restrict
      ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b)
  rw [←(actual_trimmed_piece_measurePreserving Gamma F z b).lintegral_comp hm]
  change _=∫⁻ q,f (closedPieceAmbientMap Gamma F z (actualTrimmedPieceInclusion Gamma F z b q))
    ∂canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
  rw [actual_trimmed_density_integral Gamma F z b f hf]
  unfold domainGradientEnergy
  exact lintegral_congr_ae (Filter.Eventually.of_forall fun x=>congrArg ENNReal.ofReal
    (actual_complex_density_projection_eq_plane Gamma u hu x).symm)

end WP.V5.Stage1.TrimmedGradientPartition
