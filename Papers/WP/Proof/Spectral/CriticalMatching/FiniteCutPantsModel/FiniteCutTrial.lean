import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.CompleteCutModel
import Papers.WP.Proof.Spectral.CriticalMatching.ModelCoreBudget.BudgetedModelTransfer
import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.PointwiseObservedTrial

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Stage1.FiniteCutPantsModel
open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.ObservedFamily WP.V5.Stage1.ModelCoreBudget
open WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

/-- The generic cut's real model marking supplies SAME raw/domain/observed
trial witnesses and the full core/cusp budget, without a supportcluster. -/
theorem finite_cut_budgeted_trial (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z∈FiniteCut.cutOpen Delta F)
    (hgroup : FiniteCut.pieceGroup Delta F z=l.group)
    (hdomain : FiniteCut.pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group)
    (Q : PeripheralSystem Gamma 2) (bd : BoundarySystem Gamma 1)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (pants : ReferencePants R P 0)
    (hg : OriginalBD.geometricGenus Delta F z hz hf hs hd=0)
    (ζ T : ℝ) (hTrial : ActualObservedTrial ⟨bd.lengths 0,bd.lengths_pos 0⟩ ζ T) :
    ActualBudgetedCutTrial Delta F z (modelEnergy (bd.lengths 0)) ζ T := by
  let Model := sourceParabolicAtWaist (bd.lengths 0) (bd.lengths_pos 0)
  let lModel := sourceCoherentLiftAtWaist (bd.lengths 0) (bd.lengths_pos 0)
  let _ := lift_discrete (Deck Model) lModel
  let _ := native_free_of_torsionFree (Deck Model) Model.property.2
  let _ := lift_free (Deck Model) lModel
  obtain ⟨Φ,hIso,hMP,hCore,ED,A,hED,hΦ⟩ := finite_cut_pants_complete_marking
    Gamma l Delta hf F hs hd z hz hgroup hdomain Q bd R P pants hg
  let w := 2*Real.cosh (bd.lengths 0/4)
  have hw : 2<w := source_waist_parameter_gt_two (bd.lengths 0) (bd.lengths_pos 0)
  let _ := sourceSLGroup_discrete w hw
  let _ := sourceSLGroup_free w hw
  exact budgeted_physical_model_transfer Delta F z ⟨bd.lengths 0,bd.lengths_pos 0⟩
    Φ hMP ED A hED hΦ hIso hCore ζ T hTrial

end WP.V5.Stage1.FiniteCutPantsModel
