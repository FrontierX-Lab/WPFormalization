import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.FiniteCutTrial
import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.CompactPhysicalObservedFamily
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe uW vW wH
namespace WP.V5.Stage1.FiniteCutPantsModel
open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.ObservedFamily WP.V5.Stage1.ModelCoreBudget
open scoped UpperHalfPlane MatrixGroups
variable {Psi : WP.PsiTheory} {G : WeilPeterssonGeometry.{uW,vW} Psi}
  {H₀ : HyperbolicCurveGeometry.{uW,vW,wH} G} {A₀ : AmbientRealization H₀}
  {hc₀ : CompleteAmbient A₀} {B₀ : SourceBundle A₀ hc₀} {W₀ : ClassicalWPSource B₀}

/-- ONE observed-model budget precedes EVERY genuine actual finite cut and
physical two-cusp/one-boundary marking. No word-support carrier, assumed
trial/error or desired Fs identification is an input of this principal. -/
theorem source_uniform_finite_cut_budgeted_trials
    (D₀ : ClassicalBorderedSlices W₀) (F₀ : ActualFunnelFamily) (stable03 : WP.Stable 0 3)
    (d S : ℝ) (hd₀ : 0<d) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ T : ℝ,0<T ∧
    ∀ (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z∈FiniteCut.cutOpen Delta F)
    (_hgroup : FiniteCut.pieceGroup Delta F z=l.group)
    (_hdomain : FiniteCut.pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group)
    (_Q : PeripheralSystem Gamma 2) (bd : BoundarySystem Gamma 1)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (_pants : ReferencePants R P 0)
    (_hg : OriginalBD.geometricGenus Delta F z hz hf hs hd=0)
    (_hWaist : bd.lengths 0∈Icc d S),
    ActualBudgetedCutTrial Delta F z (modelEnergy (bd.lengths 0)) ζ T := by
  obtain ⟨T,hT,hTrials⟩ := source_compact_physical_observed_trials D₀ F₀ stable03 d S hd₀ ζ hζ
  refine ⟨T,hT,?_⟩
  intro Gamma l Delta _ _ hf F hs hd z hz hgroup hdomain Q bd R P pants hg hWaist
  exact finite_cut_budgeted_trial Gamma l Delta hf F hs hd z hz hgroup hdomain Q bd R P pants hg ζ T
    (hTrials ⟨bd.lengths 0,bd.lengths_pos 0⟩ hWaist)

end WP.V5.Stage1.FiniteCutPantsModel
