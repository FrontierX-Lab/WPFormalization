import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.Injective
import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualPieceTrimmedMassPositive
import Papers.WP.Proof.Spectral.Supercritical.OriginalCollarEnergy.Contraction
import Papers.WP.Proof.Spectral.Supercritical.ActualTreeMass.Source
import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedMeanMass.Native

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualLowSpaceJ
open WP.V5.Stage1.ActualRetainedJNorm
open WP.V5.Spectral.RawLowSpace
open WP.RandomGeometry WP.Critical WP.V5.DenseGeometry
open WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.ActualRetainedMeanMass
open WP.V5.Stage1.ActualWeightedCoreTrace
open WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ActualCoreMean
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance rawPositiveDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance rawPositiveFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


variable [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]

omit [IsFiniteMeasure (ActualPDE.surfaceArea l.group)] in
/-- Every actual retained leaf mass is positive by the literal retained
selector; its full collar conductance is positive at the original period. -/
theorem actual_selected_masses_conductances_pos
    (p : Fin (T.cut o).components→ℍ)
    (side : Fin k→Finset (Fin (T.cut o).components))
    (b tau : ℝ) (hb : ∀i,H.length (κ i)<b) :
    (∀j,0<WP.V5.Stage1.NativeRetainedStar.nativeRetainedLeafMass A T AC o X κ l p side b tau j) ∧
      ∀j,0<WP.V5.Stage1.NativeRetainedStar.nativeRetainedConductance A T AC o X κ l p side b tau j := by
  let E:=WP.V5.Stage1.RetainedCapBudget.retainedSourceEdges A T AC o X κ l p side
    (actualTrimmedAmbient l.group F b) b tau
  constructor
  · intro j
    exact (Finset.mem_filter.mp (WP.V5.Stage1.NativeRetainedStar.selectedEdge_mem E j)).2.1
  · intro j
    change 0<conductance (H.length (κ (WP.V5.Stage1.NativeRetainedStar.selectedEdge E j)))
      (physicalTrimmingRadius (H.length (κ (WP.V5.Stage1.NativeRetainedStar.selectedEdge E j))) b)
    exact div_pos (H.length_pos _) (fullResistance_pos _
      (physicalTrimmingRadius_pos _ b (H.length_pos _) (hb _)))

omit [IsFiniteMeasure (ActualPDE.surfaceArea l.group)] in
/-- The actual collapsed root mass is positive because it contains the
positive-genus original root's genuinely positive masked physical cell.
No selected-cap fraction or positive-root-mass result field is supplied. -/
theorem actual_retained_root_mass_pos
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (side : Fin k→Finset (Fin (T.cut o).components))
    (hside : ∀i,(T.cut o).IsSide i (side i)) (hgen : ∀i,(T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0<(T.cut o).genus root)
    (b tau : ℝ) (hb0 : 0≤b) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hiso : ∀i∈WP.V5.Stage1.RetainedCapBudget.retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau,
      side i={WP.RandomGeometry.PlanarCut.childEnd (T.cut o) side i}) :
    0<WP.V5.Stage1.NativeRetainedStar.nativeRetainedRootMass A T AC o X κ l p side b tau := by
  let E:=WP.V5.Stage1.RetainedCapBudget.retainedSourceEdges A T AC o X κ l p side
    (actualTrimmedAmbient l.group F b) b tau
  let V:=Finset.univ\E.image (WP.RandomGeometry.PlanarCut.childEnd (T.cut o) side)
  let m:=fun v : Fin (T.cut o).components=>
    (ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
      ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal
  have hF : ∀c∈F,Classes.length l.group c<b := by
    intro c hc'
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp hc'
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hd
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ i)))<b
    rw [primitiveEquiv_length,A.length_eq]
    exact hb i
  have hrootNot (i : Fin k) : root∉side i:=WP.RandomGeometry.PlanarCut.root_not_mem_planar_side (T.cut o)
    (T.cut_connected o) (fun j=>⟨side j,hside j⟩) root hrootpos i (side i) (hside i) (hgen i)
  have hmem : root∈V := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    rintro h
    obtain ⟨i,_,heq⟩:=Finset.mem_image.mp h
    exact hrootNot i (heq ▸ (WP.RandomGeometry.PlanarCut.child_mem_parent_not (T.cut o) side hside i).1)
  have hpos : 0 < m root := by
    have hA:=actual_piece_trimmed_mass_pos l.group F HS HD (p root) (hp root)
      (source_lift_finite_area (B).surface hc l) b hb0 hF hsmall
    exact ENNReal.toReal_pos hA.ne' (ne_top_of_le_ne_top
      (finiteCutQuotientSurface l.group (source_lift_finite_area (B).surface hc l) F HS HD (p root) (hp root)).finite_area
      (measure_mono (subset_univ _)))
  have hs : m root≤∑v∈V,m v:=Finset.single_le_sum (f:=m) (fun _ _=>ENNReal.toReal_nonneg) hmem
  have heq:=actual_root_mass_eq_unselected_original_children A T AC o X κ hκ l
    (Cuts.cut o X κ hκ) p hp hY side hside b tau hF hiso
  change WP.V5.Stage1.NativeRetainedStar.nativeRetainedRootMass A T AC o X κ l p side b tau=∑v∈V,m v at heq
  rw [heq]
  exact hpos.trans_le hs

end WP.V5.Stage1.ActualLowSpaceJ
