import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeBoundarySlots.Sums

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.OriginalNativeBoundarySlots
open MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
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
local instance originalSourceDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance originalSourceFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- The normal intrinsic completion theorem is applied to the GIVEN caller,
not a separately chosen native family. This is not an area/cardinality argument. -/
theorem same_caller_native_completions
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model) :
    Nonempty (∀c,SameImageCompletionData (Q (p c) (hp c)) (R c)) := by
  have hex (c : Fin (T.cut o).components) :
      Nonempty (SameImageCompletionData (Q (p c) (hp c)) (R c)) := by
    have hQY : (Q (p c) (hp c)).point '' intrinsicInterior (Q (p c) (hp c)).model=
        (R c).point '' intrinsicInterior (R c).model := by
      dsimp only [IntrinsicULift.sourceFiniteCutPiece]
      rw [IntrinsicULift.sourcePiece_image]
      change (sourceIsometry (B).surface hc l) ''
        (closedPieceAmbientMap l.group F (p c) ''
          intrinsicInterior (OriginalBD.borderedGeometry l.group F (p c) (hp c)
            (source_lift_finite_area (B).surface hc l) HS HD))=_
      rw [IntrinsicBoundary.ambient_image_interior]
      exact hY c
    have hI : (intrinsicInterior (Q (p c) (hp c)).model).Nonempty := by
      refine ⟨(Q (p c) (hp c)).model.surface.project (p c),p c,?_,rfl⟩
      change p c∈interior (pieceDomain l.group F (p c))
      rw [pieceDomain_interior_eq_component l.group F (p c) (hp c)]
      exact mem_cutComponent l.group F (p c) (hp c)
    exact WP.Geometry.Classical.same_image_intrinsic_completion B hc (Q (p c) (hp c)) (R c)
      (IntrinsicULift.sourceFiniteCutPiece_region B hc l F₀ HS₀ HD₀ (p c) (hp c))
      (IntrinsicULift.sourceFiniteCutPiece_boundaryData B hc l F₀ HS₀ HD₀ (p c) (hp c))
      (Cuts.region o X κ hκ c) (Cuts.boundary o X κ hκ c) hI hQY
  exact ⟨fun c=>Classical.choice (hex c)⟩

/-- SAME original cut, given same-image caller family, complete native
physical circles and exact physical periods. No endpoint/coretrace estimate
or Neumann-gap assertion is an input or an output. -/
theorem original_native_boundary_dictionary
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model) :
    ∃ e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c),
      (∀ c v,finiteCutBoundaryPeriod l.group F HS HD (p c) (hp c) v=
        H.length (κ (nativeBoundaryEquiv A T AC Cuts o X κ hκ l c (p c) (hp c) (e c) v).val.1)) ∧
      ∀ c (f : ConnectedComponents (ConvexDomain.boundary (pieceGroup l.group F (p c))
        (pieceDomain l.group F (p c))) → ℝ≥0∞),
        (∑' s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s=c},
          f ((nativeBoundaryEquiv A T AC Cuts o X κ hκ l c (p c) (hp c) (e c)).symm s))=
          ∑' v,f v := by
  obtain ⟨e⟩:=same_caller_native_completions A T AC Cuts o X κ hκ l p hp hY
  exact ⟨e,fun c=>nativeBoundaryEquiv_period A T AC Cuts o X κ hκ l c (p c) (hp c) (e c),
    fun c=>native_boundary_tsum_reindex A T AC Cuts o X κ hκ l c (p c) (hp c) (e c)⟩

end WP.V5.Stage1.OriginalNativeBoundarySlots
