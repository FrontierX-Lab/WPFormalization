import Papers.WP.Proof.Geometry.ActualTrimmedPoincare.ActualTrimmedPoincare
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualCutFormEnergy

/-! The SAME actual ambient smooth L2 function supplies its genuine L2 weak
restriction on the literal trimmed caller. The exact actual gradient has at
most the original ambient closed-graph energy. No caller/H1 result is a field. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Task2.CriticalMoving

theorem actual_ambient_trimmed_domainPlaneLift_eq (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : OrbitSurface Gamma → ℂ) :
    EqOn (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
      (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall)
      (u ∘ closedPieceAmbientMap Gamma F z ∘ actualTrimmedPieceInclusion Gamma F z b))
      (planeLift Gamma u) (planeInterior (actualTrimmedPieceDomain Gamma F z b)) := by
  intro p hp
  obtain ⟨hpos, hpc⟩ := hp
  simp only [domainPlaneLift, planeLift, ActualPDE.zeroExtendedLift, dite_eq_left hpos,
    Function.comp_apply]
  rw [actual_trimmed_projection_triangle Gamma F z b
    (basePoint (pieceDomain Gamma F z) (pieceDomain_interior_nonempty Gamma F z hz))
    (basePoint (actualTrimmedPieceDomain Gamma F z b)
      (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall))
    _ (interior_subset hpc)]
  change u (ambientMap Gamma F z (projection (pieceGroup Gamma F z) (pieceDomain Gamma F z)
    _ _).val) = _
  rw [projection_val_of_mem _ _ _ _
    (actualTrimmedPieceDomain_subset Gamma F z b (interior_subset hpc)), ambientMap_project]

theorem actual_ambient_trimmed_L2_weak_restriction (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : OrbitSurface Gamma → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Gamma u) :
    let U := u ∘ closedPieceAmbientMap Gamma F z ∘ actualTrimmedPieceInclusion Gamma F z b
    MemLp U 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)) ∧
    WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) U)
      (fun p => fderiv ℝ (planeLift Gamma u) p (1, 0))
      (fun p => fderiv ℝ (planeLift Gamma u) p (0, 1)) := by
  constructor
  · exact actual_original_mask_L2_pullback Gamma F z b (u ∘ closedPieceAmbientMap Gamma F z)
      ((actual_closed_cut_memLp Gamma F z hz hu.2).mono_measure Measure.restrict_le_self)
  · apply weakGradientOn_congr (planeInterior_isOpen _).measurableSet
      (weakGradientOn_of_C1 (planeInterior_isOpen _) _
        ((actual_smooth_plane_C1 Gamma u hu).mono (fun _ hp => hp.1)))
    exact (actual_ambient_trimmed_domainPlaneLift_eq Gamma F hs hd z hz b hb hsmall u).symm

theorem actual_ambient_trimmed_gradient_energy_le_closed (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (u : OrbitSurface Gamma → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Gamma u) :
    domainGradientEnergy (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
      (fun p => fderiv ℝ (planeLift Gamma u) p (1, 0))
      (fun p => fderiv ℝ (planeLift Gamma u) p (0, 1)) ≤
      WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG (hu.2.toLp u) := by
  have hmono : domainGradientEnergy (pieceGroup Gamma F z)
      (actualTrimmedPieceDomain Gamma F z b)
      (fun p => fderiv ℝ (planeLift Gamma u) p (1, 0))
      (fun p => fderiv ℝ (planeLift Gamma u) p (0, 1)) ≤
      domainGradientEnergy (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (fun p => fderiv ℝ (planeLift Gamma u) p (1, 0))
        (fun p => fderiv ℝ (planeLift Gamma u) p (0, 1)) := by
    unfold domainGradientEnergy
    exact lintegral_mono' (Measure.restrict_mono (inter_subset_inter_right _
      (actualTrimmedPieceDomain_subset Gamma F z b)) le_rfl) le_rfl
  apply hmono.trans
  rw [actual_cut_domain_gradient_energy_eq Gamma F z u (hu.1.of_le (by simp)),
    actual_closed_cut_lintegral Gamma F z hz _
      (continuous_complexSurfaceGradientDensity Gamma u
        (hu.1.of_le (by simp))).measurable.ennreal_ofReal,
    actual_smooth_closed_energy_eq_surface_integral Gamma hG u hu]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end WP.V5.Stage1.FermiCollar
