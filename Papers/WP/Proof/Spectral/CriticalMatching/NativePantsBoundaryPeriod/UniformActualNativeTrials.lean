import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.ActualNativeCatalogues
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.UniformFiniteCutTrial

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe uW vW wH uB vB uHP vHP
namespace WP.V5.Stage1.NativePantsBoundaryPeriod
open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift
open WP.V5.ActualCutFibre WP.V5.CutCoreDictionary
open WP.External WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut FiniteCut.IntrinsicBoundary
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.ModelCoreBudget WP.V5.Stage1.FiniteCutPantsModel
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Psi : WP.PsiTheory} {G : WeilPeterssonGeometry.{uW,vW} Psi}
  {H₀ : HyperbolicCurveGeometry.{uW,vW,wH} G} {A₀ : AmbientRealization H₀}
  {hc₀ : CompleteAmbient A₀} {B₀ : SourceBundle A₀ hc₀} {W₀ : ClassicalWPSource B₀}

/-- ONE support/height budget precedes EVERY actual source finite-cut pants
completion. Its group/core and complete end/boundary systems are constructed
internally, and the model energy is evaluated at the SAME native physical
boundary period. No desired Fs identification, trial/error family or random
good-neighborhood event is a premise. -/
theorem source_uniform_actual_native_pants_trials
    (D₀ : ClassicalBorderedSlices W₀) (F₀ : ActualFunnelFamily) (stable03 : WP.Stable 0 3)
    (d S : ℝ) (hd₀ : 0<d) (ζ : ℝ) (hζ : 0<ζ) :
    ∃ T : ℝ,0<T ∧
    ∀ (B : BorderedGeometry.{uB,vB}) (hc : B.surface.domain=univ)
      (_h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface)),
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    ∀ (F : Finset (Classes.Primitive l.group))
      (hs : ∀ c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)))
      (hd : ∀ c∈F,∀ c'∈F,c≠c'→Disjoint (Classes.trace l.group c) (Classes.trace l.group c'))
      (z : ℍ) (hz : z∈cutOpen l.group F),
    let hf := source_lift_finite_area B.surface hc l
    let N := OriginalBD.borderedGeometry l.group F z hz hf hs hd
    ∀ (_hp : WP.External.PantsCluster.HasPantsTopology (liftBordered.{uHP,vHP} N))
      (_hb : N.boundaries=1) (_hArea : N.surface.area univ=ENNReal.ofReal (2*Real.pi))
      (j : Fin N.boundaries)
      (_hWaist : N.curves.length ((boundaryRealization l.group F z hz hf hs hd).curve j)∈Icc d S),
      ActualBudgetedCutTrial l.group F z
        (modelEnergy (N.curves.length ((boundaryRealization l.group F z hz hf hs hd).curve j))) ζ T := by
  obtain ⟨T,hT,hTrials⟩ := source_uniform_finite_cut_budgeted_trials D₀ F₀ stable03 d S hd₀ ζ hζ
  refine ⟨T,hT,?_⟩
  intro B hc h l
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  dsimp only
  intro F hs hd z hz hp hb hArea j hWaist
  let Gamma := cutSurface (sourceGroup B.surface h) l F z
  let lH := cutLift (sourceGroup B.surface h) l F z
  have hgroup : pieceGroup l.group F z=lH.group := (cutLift_group (sourceGroup B.surface h) l F z).symm
  obtain ⟨hg,Q,bd,hbd⟩ := actual_native_pants_catalogues B hc h l F hs hd z hz hp hb hArea
  have hperiod : bd.lengths 0=(OriginalBD.borderedGeometry l.group F z hz
      (source_lift_finite_area B.surface hc l) hs hd).curves.length
        ((boundaryRealization l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).curve j) := by
    simpa only [Subsingleton.elim (Fin.cast hb j) (0 : Fin 1)] using hbd j
  let ref := W₀.typeData 0 3 stable03
  have out := hTrials Gamma lH l.group (source_lift_finite_area B.surface hc l) F hs hd z hz
    hgroup (native_core_eq B hc h l F hs hd z hz) Q bd ref.reference ref.referencePeripheral ref.pants hg
      (hperiod.symm ▸ hWaist)
  rw [hperiod] at out
  exact out

end WP.V5.Stage1.NativePantsBoundaryPeriod
