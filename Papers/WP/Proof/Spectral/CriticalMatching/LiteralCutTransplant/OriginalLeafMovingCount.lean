import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.NativeMovingTrialCount
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.OriginalLeafTrials
import Papers.WP.Proof.Geometry.ActualGraphTrialLowSpace.ActualGraphConstantMode

/-! The original source version of the deterministic implication in (K.18).
The native completion, frame data and period are attached to the very same
marked leaves that are counted in the WP integration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.LeafNeighborhood
open WP.V5.PreassignedCut WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.CutNeighborhood
open WP.V5.ActualCutFibre WP.V5.CutCoreDictionary WP.V5.Stage1.NativePantsBoundaryPeriod
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.IntrinsicBoundary
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B₀ : SourceBundle A hc₀} {W₀ : ClassicalWPSource B₀}

/-- The exact K.17 trials of one original catalogue use the same actual
native chambers and original physical waists as its marked cut. The
input joint injection guarantees the requisite injectivity on each core. -/
theorem source_original_pants_leaf_joint_trials
    (D : ClassicalBorderedSlices W₀)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (g n k : ℕ) (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (hB : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)) (G₀ : ℕ) :
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
    ∀ (leaf : Fin k → Fin (T.cut o).components) (_hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
      (c a : ℝ) (_hc' : 0 < c) (_ha : 0 < a)
      (_hDef : ∀ i, a*c^2 ≤ 1/4-modelEnergy (H.length (κ i))),
    ∃ (z : Fin k → ℍ) (_hz : ∀ i,z i ∈ cutOpen l.group F),
      (∀ i, sourceImage B hc l F (z i) =
        ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) ∧
      (Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius G₀ c)) →
      ∀ i, ActualNativeMovingFunnelTrial l.group
        (ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) (edgeGoodRadius G₀ c))
        G₀ c a (modelEnergy (H.length (κ i))) (H.length (κ i))) := by
  dsimp only
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  let hF := source_lift_finite_area B.surface hc l
  let FB := physicalCut A X κ
  let hsB := physicalCut_simple A T AC o X κ hκ
  let hdB := physicalCut_disjoint A T AC o X κ hκ
  let F := cutClasses B.surface hc B.curves l FB
  let hs := mappedFiniteCut_simple B.surface hc B.curves l FB hsB
  let hd := mappedFiniteCut_disjoint B.surface hc B.curves l FB hdB
  let s (i : Fin k) : Waist := ⟨H.length (κ i),H.length_pos (κ i)⟩
  intro leaf hleaf c a hc' ha hDef
  classical
  choose z hz hY he using
    fun i => exists_original_component_native_completion A T AC Cuts o X κ hκ l (leaf i)
  refine ⟨z,hz,hY,?_⟩
  intro hInj
  have hDef' (i : Fin k) : a*c^2 ≤ 1/4-actualFunnelEnergy FF (s i) := by
    rw [actual_funnel_spectral_bottom FF (s i)]
    exact hDef i
  intro i
  rcases he i with ⟨e⟩
  obtain ⟨hp,_,_,hb,hAreaP⟩ := native_pants_whole_dictionary A T AC Cuts o X κ hκ l
    i (leaf i) (hleaf i) (z i) (hz i) (hY i) e
  let C := OriginalBD.borderedGeometry l.group F (z i) (hz i) hF hs hd
  let j : Fin C.boundaries := ⟨0,by change C.boundaries = 1 at hb; omega⟩
  have hPeriodNative : C.curves.length ((boundaryRealization l.group F (z i) (hz i) hF hs hd).curve j) =
      H.length (κ i) := native_leaf_waist_period A T AC Cuts o X κ hκ l leaf hleaf i (z i) (hz i) e j
  let Γ := cutSurface (sourceGroup B.surface hB) l F (z i)
  let lΓ := cutLift (sourceGroup B.surface hB) l F (z i)
  have hGrp : pieceGroup l.group F (z i) = lΓ.group := (cutLift_group (sourceGroup B.surface hB) l F (z i)).symm
  obtain ⟨hGen,Q,bd,hBd⟩ := actual_native_pants_catalogues B hc hB l F hs hd (z i) (hz i) hp hb hAreaP
  have hBdLen : bd.lengths 0 = H.length (κ i) := by
    have hj : Fin.cast hb j = 0 := Subsingleton.elim _ _
    rw [← hj, hBd j]
    exact hPeriodNative
  have hWaist : (⟨bd.lengths 0,bd.lengths_pos 0⟩ : Waist) = s i := Subtype.ext hBdLen
  let ref := W₀.typeData 0 3 hs03
  have hInjᵢ := ((joint_projection_injective_iff l.group (fun _ => F) z _).mp hInj).1 i
  have out := actual_native_K17_trial_of_original_pants_cut D M N FF hs03 Γ lΓ l.group hF F hs hd (z i) (hz i)
    hGrp (native_core_eq B hc hB l F hs hd (z i) (hz i)) Q bd ref.reference ref.referencePeripheral ref.pants hGen
    G₀ c a hc' ha (hWaist.symm ▸ hDef' i) hInjᵢ
  rw [hWaist,hBdLen,actual_funnel_spectral_bottom FF (s i)] at out
  exact out

/-- The native count transfer, with the analytic cutoff index chosen
independently of the actual genus. -/
theorem source_original_pants_leaf_count_at_cutoff_index
    (D : ClassicalBorderedSlices W₀)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (g n k : ℕ) (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (hB : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)) (G₀ : ℕ) :
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
    let s (i : Fin k) : Waist := ⟨H.length (κ i),H.length_pos (κ i)⟩
    ∀ (leaf : Fin k → Fin (T.cut o).components) (_hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
      (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
      (_hnc : ¬IsCompact (univ : Set (ActualPDE.Surface l.group)))
      (c a η : ℝ) (_hc' : 0 < c) (_ha : 0 < a) (_hη : 0 < η) (_ht : 0 < 1/4-a*c^2)
      (_hDef : ∀ i, (a+η)*c^2 ≤ 1/4-modelEnergy (H.length (κ i)))
      (_hMass : Real.exp (-2*Real.sqrt (a+η)*(2+Real.sqrt (c*Real.log G₀))) ≤ 3/4)
      (_hResidual : (4*Real.sqrt 40*uniformFunnelCutoffConstant) *
        Real.exp (-Real.sqrt (a+η)*(2+Real.sqrt (c*Real.log G₀))) ≤ η/4)
      (_hSmall : Real.sqrt (movingFunnelSupportArea s G₀ c / (ActualPDE.surfaceArea l.group).real univ) < 1)
      (_hShift : 2*(1/4-a*c^2)*Real.sqrt (movingFunnelSupportArea s G₀ c /
        (ActualPDE.surfaceArea l.group).real univ) ≤ η/2*c^2),
    ∃ (z : Fin k → ℍ) (_hz : ∀ i,z i ∈ cutOpen l.group F),
      (∀ i, sourceImage B hc l F (z i) =
        ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) ∧
      (Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius G₀ c)) →
      (k:ℝ≥0∞) ≤ pointSpectralMeasure (ActualOperator.laplacian l.group hG) (Ioc 0 (1/4-a*c^2))) := by
  dsimp only
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  let hF := source_lift_finite_area B.surface hc l
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea l.group) := ⟨lt_top_iff_ne_top.mpr hF⟩
  let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
  let s (i : Fin k) : Waist := ⟨H.length (κ i),H.length_pos (κ i)⟩
  intro leaf hleaf hG hnc c a η hc' ha hη ht hDef hMass hResidual hSmall hShift
  obtain ⟨z,hz,hY,hTrials⟩ := source_original_pants_leaf_joint_trials D M N FF hs03
    T AC Cuts g n k o X κ hκ hB l G₀ leaf hleaf c (a+η) hc' (add_pos ha hη) hDef
  refine ⟨z,hz,hY,?_⟩
  intro hInj
  have hArea : 0 < (ActualPDE.surfaceArea l.group).real univ :=
    ENNReal.toReal_pos (CompleteFiniteType.actual_area_positive l.group).ne' hF
  have hDef' (i : Fin k) : (a+η)*c^2 ≤ 1/4-actualFunnelEnergy FF (s i) := by
    rw [actual_funnel_spectral_bottom FF (s i)]
    exact hDef i
  refine actual_native_K18_count_of_joint_trials l.group hG hnc hArea FF s (fun _ => F) z G₀ c a η hc' ha hη ht
    hDef' hInj hMass hResidual hSmall hShift ?_
  intro i
  rw [actual_funnel_spectral_bottom FF (s i)]
  exact hTrials hInj i

/-- The exact marked original pants tuple contributes its complete positive
multiplicity on the same surface whenever its `K.11` good neighborhoods
are embedded disjointly. No abstract cut catalogue is required. -/
theorem source_original_pants_leaf_moving_count
    (D : ClassicalBorderedSlices W₀)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (g n k : ℕ) (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (hB : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)) :
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
    let s (i : Fin k) : Waist := ⟨H.length (κ i),H.length_pos (κ i)⟩
    ∀ (leaf : Fin k → Fin (T.cut o).components) (_hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
      (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
      (_hnc : ¬IsCompact (univ : Set (ActualPDE.Surface l.group)))
      (c a η : ℝ) (_hc' : 0 < c) (_ha : 0 < a) (_hη : 0 < η) (_ht : 0 < 1/4-a*c^2)
      (_hDef : ∀ i, (a+η)*c^2 ≤ 1/4-modelEnergy (H.length (κ i)))
      (_hMass : Real.exp (-2*Real.sqrt (a+η)*(2+Real.sqrt (c*Real.log g))) ≤ 3/4)
      (_hResidual : (4*Real.sqrt 40*uniformFunnelCutoffConstant) *
        Real.exp (-Real.sqrt (a+η)*(2+Real.sqrt (c*Real.log g))) ≤ η/4)
      (_hSmall : Real.sqrt (movingFunnelSupportArea s g c / (ActualPDE.surfaceArea l.group).real univ) < 1)
      (_hShift : 2*(1/4-a*c^2)*Real.sqrt (movingFunnelSupportArea s g c /
        (ActualPDE.surfaceArea l.group).real univ) ≤ η/2*c^2),
    ∃ (z : Fin k → ℍ) (_hz : ∀ i,z i ∈ cutOpen l.group F),
      (∀ i, sourceImage B hc l F (z i) =
        ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) ∧
      (Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius g c)) →
      (k:ℝ≥0∞) ≤ pointSpectralMeasure (ActualOperator.laplacian l.group hG) (Ioc 0 (1/4-a*c^2))) :=
  source_original_pants_leaf_count_at_cutoff_index D M N FF hs03 T AC Cuts g n k o X κ hκ hB l g

end WP.V5.Stage1.LiteralCutTransplant
