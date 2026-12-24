import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualClosedCutArea
import Papers.WP.Proof.Geometry.ActualWeakGradient.ActualC1FormEnergy
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ConstantWeakEnergy

/-! Actual ambient functions restrict to the SAME closed cut component.
The weak derivatives are the genuine original upstairs derivatives. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Task2.CriticalMoving ClassicalTargets

variable (Delta : Subgroup SL(2, ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z ∈ cutOpen Delta F)

theorem actual_cut_domainPlaneLift_eq (u : OrbitSurface Delta → ℂ) :
    EqOn (domainPlaneLift (pieceGroup Delta F z) (pieceDomain Delta F z)
      (pieceDomain_interior_nonempty Delta F z hz) (u ∘ closedPieceAmbientMap Delta F z))
        (planeLift Delta u) (planeInterior (pieceDomain Delta F z)) := by
  intro p hp
  obtain ⟨hp, hpc⟩ := hp
  simp only [domainPlaneLift, planeLift, ActualPDE.zeroExtendedLift, dite_eq_left hp,
    Function.comp_apply, closedPieceAmbientMap]
  rw [projection_val_of_mem _ _ _ _ (interior_subset hpc), ambientMap_project]

theorem actual_cut_restriction_weakGradient (u : OrbitSurface Delta → ℂ)
    (hu : ContDiffOn ℝ 1 (planeLift Delta u) upperPlane) :
    WeakGradientOn (planeInterior (pieceDomain Delta F z))
      (domainPlaneLift (pieceGroup Delta F z) (pieceDomain Delta F z)
        (pieceDomain_interior_nonempty Delta F z hz) (u ∘ closedPieceAmbientMap Delta F z))
      (fun p => fderiv ℝ (planeLift Delta u) p (1, 0))
      (fun p => fderiv ℝ (planeLift Delta u) p (0, 1)) := by
  apply weakGradientOn_congr (planeInterior_isOpen (pieceDomain Delta F z)).measurableSet
    (weakGradientOn_of_C1 (planeInterior_isOpen (pieceDomain Delta F z)) _
      (hu.mono (fun _ hp => hp.1)))
  exact (actual_cut_domainPlaneLift_eq Delta F z hz u).symm

theorem actual_smooth_cut_restriction_form_bound (u : OrbitSurface Delta → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Delta u) :
    neumannFormEnergy (pieceGroup Delta F z) (pieceDomain Delta F z)
      (pieceDomain_interior_nonempty Delta F z hz)
      ((actual_closed_cut_memLp Delta F z hz hu.2).toLp
        (u ∘ closedPieceAmbientMap Delta F z)) ≤
      domainGradientEnergy (pieceGroup Delta F z) (pieceDomain Delta F z)
        (fun p => fderiv ℝ (planeLift Delta u) p (1, 0))
        (fun p => fderiv ℝ (planeLift Delta u) p (0, 1)) := by
  have hw := actual_cut_restriction_weakGradient Delta F z hz u
    (actual_smooth_plane_C1 Delta u hu)
  unfold neumannFormEnergy domainWeakEnergy
  exact iInf_le_of_le (u ∘ closedPieceAmbientMap Delta F z)
    (iInf_le_of_le (actual_closed_cut_memLp Delta F z hz hu.2)
      (iInf_le_of_le rfl (iInf_le_of_le _ (iInf_le_of_le _ (iInf_le _ hw)))))

end WP.V5.Stage1.FermiCollar
