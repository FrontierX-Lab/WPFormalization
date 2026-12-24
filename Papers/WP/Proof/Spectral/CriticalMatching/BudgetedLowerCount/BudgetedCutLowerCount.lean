import Papers.WP.Proof.Spectral.CriticalMatching.BudgetedLowerCount.ActualWindowRank
import Papers.WP.Proof.Spectral.CriticalMatching.ModelCoreBudget.CutNeighborhoodBudget
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ObservationInjection

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.BudgetedLowerCount
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection WP.V5.Stage1.CuspObservation
open WP.V5.Stage1.ModelCoreBudget WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LiteralCutTransplant
open scoped UpperHalfPlane MatrixGroups

/-- SAME actual cut states give a genuine lower count in the literal positive
spectral window. Raw trials, target domain membership and projection errors
are consumed through their proved source; no count/dimension match is a premise. -/
theorem budgeted_cut_spectral_lower_count {k : ℕ}
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (t b ζ T : ℝ) (ht : t<1/4) (hb : 0<b) (hζ : 0≤ζ)
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
    [FiniteDimensional ℂ (actualWindowSpace Γ hG t)]
    (β : Fin k → ℝ) (hβ : ∀ i,β i∈Icc b (t-b))
    (F : Fin k → Finset (Classes.Primitive Γ)) (z : Fin k → ℍ)
    (hTrials : ∀ i,ActualBudgetedCutTrial Γ (F i) (z i) (β i) ζ T)
    (hinj : ∀ i,InjOn (FiniteCut.ambientMap Γ (F i) (z i)) (coreNeighborhood Γ (F i) (z i) (T+1)))
    (hdis : Pairwise (fun i j=>Disjoint
      (FiniteCut.ambientMap Γ (F i) (z i) '' coreNeighborhood Γ (F i) (z i) (T+1))
      (FiniteCut.ambientMap Γ (F j) (z j) '' coreNeighborhood Γ (F j) (z j) (T+1))))
    (hsmall : Real.sqrt k*(ζ/b)<1) :
    k≤Module.finrank ℂ (actualWindowSpace Γ hG t) := by
  classical
  choose γ hγ P hf e E he heE hE u v hu hv hA hfin hstate using hTrials
  let A := fun i=>actualCuspBand (FiniteCut.pieceGroup Γ (F i) (z i)) (γ i) (P i) 1 (hf i)
    (cuspCutHeight 1 (E i)) (cuspCutHeight 1 (e i))
  let U := fun i=>coreNeighborhood Γ (F i) (z i) (T+1)
  have hU (i : Fin k) : IsOpen (U i) := coreNeighborhood_open Γ (F i) (z i) (T+1)
  have hContain (i : Fin k) : tsupport (u i) ∪ A i ⊆ U i :=
    support_band_subset_cut_neighborhood Γ (F i) (z i) T (u i) (A i)
      (fun p hp=>((hstate i).2.2.2.2.2.2.2 p hp).1)
  have hLift := literal_cut_observation_injection Γ hG t b ζ ht hb hζ hnc β hβ F z U hU hinj hdis
    A hA (fun i=>subset_union_right.trans (hContain i)) hfin
    (fun i=>(hstate i).2.2.2.1) u v hu hv (fun i=>(hstate i).1)
    (fun i=>subset_union_left.trans (hContain i)) (fun i=>(hstate i).2.1)
    (fun i=>(hstate i).2.2.2.2.1) (fun i=>(hstate i).2.2.2.2.2.1.le)
  obtain ⟨f,hB,hfinB,hresult⟩ := hLift
  let B := fun i=>FiniteCut.ambientMap Γ (F i) (z i) '' A i
  let h := fun i=>normalizedObservationL2 Γ (B i) (hB i) (hfinB i)
  exact actual_window_dimension_lower_bound Γ hG t h (fun i=>(f i:ActualPDE.L2Space Γ))
    (Real.sqrt k*(ζ/b)) hsmall hresult.2.2.2.2.2.1

end WP.V5.Stage1.BudgetedLowerCount
