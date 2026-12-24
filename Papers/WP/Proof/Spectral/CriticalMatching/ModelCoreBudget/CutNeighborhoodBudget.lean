import Papers.WP.Proof.Spectral.CriticalMatching.ModelCoreBudget.BudgetedCutTrialGoal
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.Neighborhood

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ModelCoreBudget
open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ModelCutObservation
open WP.V5.Stage1.CutNeighborhood
open scoped UpperHalfPlane MatrixGroups

/-- The retained closed distance budget places BOTH the same raw support
and the same whole physical annulus in the original intrinsic cut tube.
No target cover injectivity or random good-event premise is introduced. -/
theorem support_band_subset_cut_neighborhood (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (T : ℝ)
    (f : WP.V5.Task2.CriticalMoving.ActualPDE.Surface (FiniteCut.pieceGroup Δ F z) → ℂ)
    (A : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z)))
    (h : ∀ p∈tsupport f ∪ A,
      Metric.infDist p (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) ''
        FiniteCut.pieceDomain Δ F z)≤T) :
    tsupport f ∪ A ⊆ coreNeighborhood Δ F z (T+1) := by
  intro p hp
  exact lt_of_le_of_lt (h p hp) (lt_add_one T)

/-- Forgetting the budget is legitimate only after constructing the SAME
budgeted witnesses; the converse would lose the uniform support information. -/
theorem budgeted_cut_trial_forget (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (β ζ T : ℝ)
    (h : ActualBudgetedCutTrial Δ F z β ζ T) : ActualCutObservedTrial Δ F z β ζ := by
  obtain ⟨γ,hγ,Q,hf,e,E,he,heE,hE,f,g,hF,hG,hA,hfin,hcf,hd,hgraph,harea,hobs,hres,_hcore,_hbudget⟩ := h
  exact ⟨γ,hγ,Q,hf,e,E,he,heE,hE,f,g,hF,hG,hA,hfin,hcf,hd,hgraph,harea,hobs,hres⟩

end WP.V5.Stage1.ModelCoreBudget
