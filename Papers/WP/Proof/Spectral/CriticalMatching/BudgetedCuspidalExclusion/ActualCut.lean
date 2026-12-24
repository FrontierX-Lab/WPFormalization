import Papers.WP.Proof.Spectral.CriticalMatching.BudgetedLowerCount.BudgetedCutLowerCount
import Papers.WP.Proof.Spectral.CriticalMatching.CutCuspBands.BandAtlasEquality

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.BudgetedCuspidalExclusion
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection WP.V5.Stage1.CuspObservation
open WP.V5.Stage1.ModelCoreBudget WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Stage1.CutCuspBands
open scoped UpperHalfPlane MatrixGroups

/-- Source 15.8(b) on the SAME genuine finite-cut bands and actual source
cusp atlas. The raw trials are the proved conclusion of part (a). Under the
paper's pointwise dimension equality, actual projection injectivity forces
zero full cuspidal multiplicity; no observation-zero premise is used. -/
theorem budgeted_cut_cuspidal_window_zero {k n : ℕ}
    (Γ : SurfaceGroup) (C : LabelledCuspGeometry Γ n)
    [DiscreteTopology C.lift.group] [IsCancelSMul C.lift.group ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group)]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (t b ζ T : ℝ) (ht : t<1/4) (hb : 0<b) (hζ : 0≤ζ)
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface C.lift.group)))
    [FiniteDimensional ℂ (actualWindowSpace C.lift.group hG t)]
    (β : Fin k → ℝ) (hβ : ∀ i,β i∈Icc b (t-b))
    (F : Fin k → Finset (Classes.Primitive C.lift.group)) (z : Fin k → ℍ)
    (hz : ∀ i,z i∈FiniteCut.cutOpen C.lift.group (F i))
    (hTrials : ∀ i,ActualBudgetedCutTrial C.lift.group (F i) (z i) (β i) ζ T)
    (hinj : ∀ i,InjOn (FiniteCut.ambientMap C.lift.group (F i) (z i))
      (coreNeighborhood C.lift.group (F i) (z i) (T+1)))
    (hdis : Pairwise (fun i j=>Disjoint
      (FiniteCut.ambientMap C.lift.group (F i) (z i) '' coreNeighborhood C.lift.group (F i) (z i) (T+1))
      (FiniteCut.ambientMap C.lift.group (F j) (z j) '' coreNeighborhood C.lift.group (F j) (z j) (T+1))))
    (hdim : Module.finrank ℂ (actualWindowSpace C.lift.group hG t)=k)
    (hsmall : Real.sqrt k*(ζ/b)<1) :
    Cusps.cuspidalLowMeasure C.atlas hG {e | e.val≤t}=0 := by
  classical
  choose γ hγ P hf e E he heE hE u v hu hv hA hfin hstate using hTrials
  let A := fun i=>actualCuspBand (FiniteCut.pieceGroup C.lift.group (F i) (z i))
    (γ i) (P i) 1 (hf i) (cuspCutHeight 1 (E i)) (cuspCutHeight 1 (e i))
  let U := fun i=>coreNeighborhood C.lift.group (F i) (z i) (T+1)
  have hU (i : Fin k) : IsOpen (U i) := coreNeighborhood_open C.lift.group (F i) (z i) (T+1)
  have hContain (i : Fin k) : tsupport (u i) ∪ A i ⊆ U i :=
    support_band_subset_cut_neighborhood C.lift.group (F i) (z i) T (u i) (A i)
      (fun p hp=>((hstate i).2.2.2.2.2.2.2 p hp).1)
  obtain ⟨f,hB,hfinB,hresult⟩ := literal_cut_observation_injection C.lift.group hG t b ζ
    ht hb hζ hnc β hβ F z U hU hinj hdis A hA
    (fun i=>subset_union_right.trans (hContain i)) hfin (fun i=>(hstate i).2.2.2.1)
    u v hu hv (fun i=>(hstate i).1) (fun i=>subset_union_left.trans (hContain i))
    (fun i=>(hstate i).2.1) (fun i=>(hstate i).2.2.2.2.1)
    (fun i=>(hstate i).2.2.2.2.2.1.le)
  let B := fun i=>FiniteCut.ambientMap C.lift.group (F i) (z i) '' A i
  let h := fun i=>normalizedObservationL2 C.lift.group (B i) (hB i) (hfinB i)
  have hOrth (i : Fin k) : h i∈(Cusps.cuspidalSubspace C.atlas)ᗮ := by
    let δ : C.lift.group := ⟨(γ i).val,FiniteCut.pieceGroup_le C.lift.group (F i) (z i) (γ i).property⟩
    have hδ : δ∈primitiveParabolics C.lift.group :=
      (FiniteCut.promotePieceParabolic C.lift.group (F i) (z i) (hz i) ⟨γ i,hγ i⟩).property
    have hAB : B i=actualCuspBand C.lift.group δ (P i) 1 (hf i)
        (cuspCutHeight 1 (E i)) (cuspCutHeight 1 (e i)) :=
      finite_cut_actual_band_image C.lift.group (F i) (z i) (γ i) (P i) (hf i) _ _
    have hA' : MeasurableSet (actualCuspBand C.lift.group δ (P i) 1 (hf i)
        (cuspCutHeight 1 (E i)) (cuspCutHeight 1 (e i))) := hAB ▸ hB i
    have hfin' : ActualPDE.surfaceArea C.lift.group (actualCuspBand C.lift.group δ (P i) 1 (hf i)
        (cuspCutHeight 1 (E i)) (cuspCutHeight 1 (e i)))≠⊤ := hAB ▸ hfinB i
    have heq : h i=normalizedObservationL2 C.lift.group
        (actualCuspBand C.lift.group δ (P i) 1 (hf i) (cuspCutHeight 1 (E i)) (cuspCutHeight 1 (e i)))
        hA' hfin' := by
      dsimp only [h]
      congr 1
    rw [heq]
    exact labelled_primitive_band_cuspidal_orthogonal Γ C δ hδ (P i) (hf i)
      (e i) (E i) (he i) (heE i) (hE i) hA' hfin'
  exact cuspidal_window_zero_of_observation_injective C.lift.group C.atlas hG t h hOrth
    (hresult.2.2.2.2.2.2 hdim hsmall)

/-- On the fixed actual operator the normal classical split transfers the
proved vanishing to the exact full residual window, including multiplicity. -/
theorem residual_window_eq_total_of_cuspidal_window_zero
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ)
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hSplit : Cusps.SpectralSplitIdentificationTarget C hG) (t : ℝ)
    (hzero : Cusps.cuspidalLowMeasure C hG {e | e.val≤t}=0) :
    Cusps.residualLowMeasure C hG {e | e.val≤t}=
      ActualOperator.lowEnergyMeasure Γ hG {e | e.val≤t} := by
  have h := congrArg (fun μ : Measure ActualOperator.LowEnergy=>μ {e | e.val≤t}) hSplit.2.2.2
  rw [Measure.add_apply,hzero,add_zero] at h
  exact h.symm

end WP.V5.Stage1.BudgetedCuspidalExclusion
