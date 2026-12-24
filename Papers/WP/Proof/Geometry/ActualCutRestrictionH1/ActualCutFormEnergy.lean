import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualCutWeakRestriction
import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.ClosedGraphNeckEnergy

/-! Restriction to the genuine closed component compares the SAME actual
Neumann weak form with the original closed-graph energy. No Rayleigh/star
bound is assumed. The null boundary and the actual area map do the work. -/

noncomputable section

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Task2.CriticalMoving ClassicalTargets

variable (Delta : Subgroup SL(2, ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z ∈ cutOpen Delta F)

theorem actual_cut_density_integral (f : OrbitSurface Delta → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (closedPieceAmbientMap Delta F z x)
      ∂canonicalArea (pieceGroup Delta F z) (pieceDomain Delta F z)) =
    ∫⁻ x in OrbitSurface.fundamentalDomain (pieceGroup Delta F z) ∩ pieceDomain Delta F z,
      f (OrbitSurface.projection Delta x) ∂volume := by
  let Gamma := pieceGroup Delta F z
  let C := pieceDomain Delta F z
  have hm := hf.comp (ambientMap_continuous Delta F z).measurable
  calc
    (∫⁻ x, f (closedPieceAmbientMap Delta F z x) ∂canonicalArea Gamma C) =
        ∫⁻ x in imageDomain Gamma C, f (ambientMap Delta F z x) ∂OrbitSurface.area Gamma := by
      rw [← canonicalArea_map Gamma C (pieceDomain_invariant Delta F z)
        (pieceDomain_closed Delta F z)]
      exact (lintegral_map hm measurable_subtype_coe).symm
    _ = _ := by
      rw [OrbitSurface.area, OrbitSurface.areaFrom,
        setLIntegral_map (f := fun x => f (ambientMap Delta F z x))
          (imageDomain_closed Gamma C (pieceDomain_invariant Delta F z)
          (pieceDomain_closed Delta F z)).measurableSet hm
          (OrbitSurface.measurable_projection Gamma),
        preimage_imageDomain Gamma C (pieceDomain_invariant Delta F z),
        Measure.restrict_restrict (pieceDomain_closed Delta F z).measurableSet]
      dsimp only [Gamma]
      simp only [ambientMap_project, inter_comm]

theorem actual_cut_domain_gradient_energy_eq (u : OrbitSurface Delta → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Delta u) UpperHalfPlane.upperHalfPlaneSet) :
    domainGradientEnergy (pieceGroup Delta F z) (pieceDomain Delta F z)
      (fun p => fderiv ℝ (planeLift Delta u) p (1, 0))
      (fun p => fderiv ℝ (planeLift Delta u) p (0, 1)) =
      ∫⁻ x, ENNReal.ofReal (complexSurfaceGradientDensity Delta u hu
        (closedPieceAmbientMap Delta F z x))
          ∂canonicalArea (pieceGroup Delta F z) (pieceDomain Delta F z) := by
  rw [actual_cut_density_integral Delta F z _
    (continuous_complexSurfaceGradientDensity Delta u hu).measurable.ennreal_ofReal]
  unfold domainGradientEnergy
  exact lintegral_congr_ae (Eventually.of_forall fun x => congrArg ENNReal.ofReal
    (actual_complex_density_projection_eq_plane Delta u hu x).symm)

theorem actual_smooth_cut_form_le_closed_energy
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Delta))
    (u : OrbitSurface Delta → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Delta u) :
    neumannFormEnergy (pieceGroup Delta F z) (pieceDomain Delta F z)
      (pieceDomain_interior_nonempty Delta F z hz)
      ((actual_closed_cut_memLp Delta F z hz hu.2).toLp
        (u ∘ closedPieceAmbientMap Delta F z)) ≤
      WP.V5.DenseSpectral.ActualDualEnergy.energy Delta hG (hu.2.toLp u) := by
  apply (actual_smooth_cut_restriction_form_bound Delta F z hz u hu).trans
  rw [actual_cut_domain_gradient_energy_eq Delta F z u (hu.1.of_le (by simp)),
    actual_closed_cut_lintegral Delta F z hz _
      (continuous_complexSurfaceGradientDensity Delta u
        (hu.1.of_le (by simp))).measurable.ennreal_ofReal,
    actual_smooth_closed_energy_eq_surface_integral Delta hG u hu]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end WP.V5.Stage1.FermiCollar
