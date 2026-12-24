import Papers.WP.Proof.Spectral.Huang.WeakCarrierFinite
import Papers.WP.Proof.Geometry.ActualCutFillingCarrier.Lengths

/-! Perimeter control for a filling primitive in an actual finite-cut component.
The two places needing the topology of a component use `weak_cut_SL_finite_type`.
This retains the geometric parts of the finite-cut argument independently of
any WP realization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe uB vB
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Pointwise
namespace WP.V5.Spectral.RecordsProof

section
open WP.V5.CutFillingLift
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Stage1.IntrinsicULift
open WP.V5.Spectral.NativeCoreRouting WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- A filling primitive intersects every interior primitive of its component. -/
private theorem weak_sourcePiece_fullFilling_intersects_interior
    (B : BorderedGeometry.{uB, vB}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface))
    (F : Finset (Classes.Primitive l.group))
    (hs : let := source_lift_free B.surface l
      ∀ a ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd : let := source_lift_free B.surface l
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    let Q := IntrinsicBoundary.intrinsicPiece l.group F z hz
        (source_lift_finite_area B.surface hc l) hs hd
    let S := sourcePiece B hc l Q
    ∀ alpha beta : S.model.curves.Primitive,
      FullFilling S.model S.boundary alpha →
      S.model.curves.trace beta ⊆ intrinsicInterior S.model →
      ¬Disjoint (S.model.curves.trace beta) (S.model.curves.trace alpha) := by
  classical
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  dsimp only
  intro alpha beta hFill hBeta hDisj
  let Q := OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
  have hF : FullFilling Q
      (IntrinsicBoundary.boundaryRealization l.group F z hz
          (source_lift_finite_area B.surface hc l) hs hd)
      alpha.down :=
    (lift_fullFilling_iff Q _ alpha.down).mp hFill
  have hI : Q.curves.trace beta.down ⊆ intrinsicInterior Q :=
      (lift_trace_interior_iff Q beta).mp hBeta
  change Disjoint ((liftBordered.{uB, vB} Q).curves.trace beta)
    ((liftBordered.{uB, vB} Q).curves.trace alpha) at hDisj
  rw [lift_trace_value.{uB, vB} Q beta, lift_trace_value.{uB, vB} Q alpha] at hDisj
  have hD : Disjoint (Q.curves.trace beta.down) (Q.curves.trace alpha.down) := by
    apply Set.disjoint_left.mpr
    intro p hpB hpA
    exact Set.disjoint_left.mp hDisj ⟨p, hpB, rfl⟩ ⟨p, hpA, rfl⟩
  obtain ⟨p, _, hSub, hCusp⟩ :=
    WP.V5.Stage1.BoundaryCylinder.fullFilling_disjoint_interior_forces_cusp
      Q _ alpha.down beta.down hF hD hI
  exact WP.V5.FiniteCutCusp.whole_cusp_no_primitive l.group
    (source_lift_finite_area B.surface hc l) F hs hd z hz
    (weak_cut_SL_finite_type B hc h l F hs hd z hz).1
    (curveComplementComponent Q alpha.down p) hCusp beta.down hSub

end

section
open WP.V5.CutFillingNonsimple
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.FiniteCutCusp
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

/-- A filling primitive cannot be carried by a simple extension of the cut. -/
private theorem weak_no_fullFilling_trace_in_simple_extension
    (B : BorderedGeometry.{uB, vB}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface))
    (F E : Finset (Classes.Primitive l.group)) (hFE : F ⊆ E)
    (hs : let := source_lift_free B.surface l
      ∀ a ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd : let := source_lift_free B.surface l
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (hsE : let := source_lift_free B.surface l
      ∀ a ∈ E, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hdE : let := source_lift_free B.surface l
      ∀ a ∈ E, ∀ b ∈ E, a ≠ b → Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    let hf := source_lift_finite_area B.surface hc l
    let Q := OriginalBD.borderedGeometry l.group F z hz hf hs hd
    ∀ alpha : Q.curves.Primitive, ∀ R : BoundaryRealization Q,
      FullFilling Q R alpha →
          ¬closedPieceAmbientMap l.group F z '' Q.curves.trace alpha ⊆ cutTrace l.group E := by
  classical
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  dsimp only
  intro alpha R hFill hTrace
  obtain ⟨w, hw, hwE⟩ := exists_chamber_point_off_cut l.group F E z hz
  let : IsCyclic (pieceGroup l.group E w) := extended_child_group_cyclic l.group
    (source_lift_finite_area B.surface hc l) F E hFE hs hd z hz w hw hwE alpha R hFill hTrace
  exact (weak_cut_SL_finite_type B hc h l E hsE hdE w hwE).2 inferInstance

private theorem weak_fullFilling_ambient_nonsimple_and_interior
    (B : BorderedGeometry.{uB, vB}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface))
    (F : Finset (Classes.Primitive l.group))
    (hs : let := source_lift_free B.surface l
      ∀ a ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd : let := source_lift_free B.surface l
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    let hf := source_lift_finite_area B.surface hc l
    let Q := OriginalBD.borderedGeometry l.group F z hz hf hs hd
    let R := IntrinsicBoundary.boundaryRealization l.group F z hz hf hs hd
    ∀ alpha : Q.curves.Primitive, FullFilling Q R alpha →
      Q.curves.trace alpha ⊆ intrinsicInterior Q ∧
      ¬SimpleTrace (CompleteFiniteType.completeBorderedGeometry l.group hf)
        (IntrinsicBoundary.ambientPrimitiveImage l.group F z hz hs hd alpha) := by
  classical
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  dsimp only
  intro alpha hFill
  let hf := source_lift_finite_area B.surface hc l
  let Q := OriginalBD.borderedGeometry l.group F z hz hf hs hd
  let R := IntrinsicBoundary.boundaryRealization l.group F z hz hf hs hd
  let delta := IntrinsicBoundary.ambientPrimitiveImage l.group F z hz hs hd alpha
  have hTrace : closedPieceAmbientMap l.group F z '' Q.curves.trace alpha =
      Classes.trace l.group delta :=
    IntrinsicBoundary.ambientPrimitiveImage_trace l.group F z hz hs hd hf alpha
  have hNon : (intrinsicInterior Q).Nonempty :=
    ⟨Q.surface.project z, z, component_subset_interior_domain l.group F z
      (mem_cutComponent l.group F z hz), rfl⟩
  obtain ⟨BC, _, _⟩ := WP.Geometry.Classical.bordered_geodesic_classics Q R hNon
  have hInterior : Q.curves.trace alpha ⊆ intrinsicInterior Q := by
    rcases BC.interior_or_boundary alpha with hi|⟨j, hj⟩
    · exact hi
    · apply False.elim
      apply weak_no_fullFilling_trace_in_simple_extension B hc h l F F
        (fun _ hh => hh) hs hd hs hd z hz alpha R hFill
      rw [hTrace]
      change Classes.trace l.group
          (IntrinsicBoundary.ambientPrimitiveImage l.group F z hz hs hd alpha) ⊆ _
      rw [← hj, IntrinsicBoundary.boundary_projection_original]
      intro p hp
      exact ⟨_, (boundaryComponentLift l.group F hs hd z hz
        (IntrinsicBoundary.physicalIndex l.group F z hz hf hs hd j)).val.1.property, hp⟩
  refine ⟨hInterior, ?_⟩
  intro hSimple
  have hi : Classes.trace l.group delta ⊆ ambientComponentImage l.group F z := by
    rw [← hTrace, ← IntrinsicBoundary.ambient_image_interior l.group F z hz hf hs hd]
    exact image_mono hInterior
  have hAvoid : Disjoint (Classes.trace l.group delta) (cutTrace l.group F) := by
    apply Set.disjoint_left.mpr
    intro p hp hCut
    obtain ⟨x, hx, rfl⟩ := hi hp
    exact cutComponent_subset l.group F z hx hCut
  have hsE : ∀ a ∈ insert delta F,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hSimple
    · exact hs a ha
  have hdE : ∀ a ∈ insert delta F, ∀ b ∈ insert delta F, a ≠ b →
      Disjoint (Classes.trace l.group a) (Classes.trace l.group b) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · exact hAvoid.mono_right
          (show Classes.trace l.group b ⊆ cutTrace l.group F from fun p hp => ⟨b, hb, hp⟩)
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hAvoid.mono_right
          (show Classes.trace l.group a ⊆ cutTrace l.group F from fun p hp => ⟨a, ha, hp⟩)).symm
      · exact hd a ha b hb hab
  apply weak_no_fullFilling_trace_in_simple_extension B hc h l F (insert delta F)
    (Finset.subset_insert _ _) hs hd hsE hdE z hz alpha R hFill
  rw [hTrace]
  exact fun p hp => ⟨delta, Finset.mem_insert_self _ _, hp⟩

end

section
open WP.V5.CutFillingMinimum
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.CutSimplicity WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift
open WP.V5.Stage1.PrimitiveNetwork WP.V5.Stage1.CarrierSourceExistence WP.V5.Stage1.CarrierReverse
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- The filled component realizes the minimal carrier. -/
private theorem weak_cut_filling_minimal_carrier
    (B : BorderedGeometry.{uB, vB}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface))
    (F : Finset (Classes.Primitive l.group))
    (hs : let := source_lift_free B.surface l
      ∀ a ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd : let := source_lift_free B.surface l
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    let Q0 := IntrinsicBoundary.intrinsicPiece l.group F z hz
        (source_lift_finite_area B.surface hc l) hs hd
    let P0 := sourcePiece B hc l Q0
    ∀ (gamma : B.curves.Primitive), ¬SimpleTrace B gamma →
      ∀ alpha : P0.model.curves.Primitive, P0.primitiveProjection alpha = gamma →
      B.curves.trace gamma ⊆ P0.point '' intrinsicInterior P0.model →
      FullFilling P0.model P0.boundary alpha →
      MinimalCarrierImage B gamma (P0.point '' intrinsicInterior P0.model) := by
  classical
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  dsimp only
  intro gamma hNS alpha hAlpha hContain hFill
  let Q0 := IntrinsicBoundary.intrinsicPiece l.group F z hz
      (source_lift_finite_area B.surface hc l) hs hd
  let P0 := sourcePiece B hc l Q0
  let RP := sourcePiece_region B hc l Q0
    (RegionCompletion.intrinsicRegionData l.group F z hz hs hd
        (source_lift_finite_area B.surface hc l))
  let BP := sourcePiece_boundaryData B hc l Q0
    (IntrinsicBoundary.intrinsicBoundaryData l.group F z hz
        (source_lift_finite_area B.surface hc l) hs hd)
  let Q := actualNonsimpleSupport B hc l gamma hNS
  have hSub : Q.piece.point '' intrinsicInterior Q.piece.model ⊆
      P0.point '' intrinsicInterior P0.model := by
    apply Q.minimal P0 RP BP
    intro delta hd0
    have he : delta = gamma := Finset.mem_singleton.mp hd0
    subst delta
    exact hContain
  have hEq : Q.piece.point '' intrinsicInterior Q.piece.model =
      P0.point '' intrinsicInterior P0.model := by
    by_contra hNe
    have hQn : (Q.piece.point '' intrinsicInterior Q.piece.model).Nonempty :=
      (WP.Critical.ShortConfiguration.primitive_trace_nonempty B gamma).mono
        (Q.contains gamma (Finset.mem_singleton_self gamma))
    obtain ⟨j, hMeet⟩ :=
        proper_nested_boundary_meeting B Q.piece Q.region _ P0.image_connected hSub hQn hNe
    let delta := Q.piece.primitiveProjection (Q.piece.boundary.curve j)
    have hDelta : B.curves.trace delta ⊆ P0.point '' intrinsicInterior P0.model :=
      nested_boundary_trace_subset B hc P0 Q.piece RP Q.region hSub j hMeet
    obtain ⟨beta, hBeta, hBetaInterior⟩ :=
        WP.V5.Stage1.SupportFilling.exists_native_primitive_interior P0 RP delta hDelta
    have hDisjAmbient : Disjoint (B.curves.trace delta) (B.curves.trace gamma) :=
      (disjoint_frontier_iff_isOpen.mpr Q.piece.image_open).mono
        (boundary_trace_subset_frontier B Q.piece Q.region j)
        (Q.contains gamma (Finset.mem_singleton_self gamma))
    have hDisj : Disjoint (P0.model.curves.trace beta) (P0.model.curves.trace alpha) := by
      apply Set.disjoint_left.mpr
      intro p hpB hpA
      apply Set.disjoint_left.mp hDisjAmbient
      · rw [← hBeta, WP.Critical.PantsCluster.intrinsicPiece_trace_projection]
        exact ⟨p, hpB, rfl⟩
      · rw [← hAlpha, WP.Critical.PantsCluster.intrinsicPiece_trace_projection]
        exact ⟨p, hpA, rfl⟩
    exact weak_sourcePiece_fullFilling_intersects_interior B hc h l F hs hd z hz
      alpha beta hFill hBetaInterior hDisj
  refine ⟨hContain, ?_⟩
  intro Z RZ BZ hZ
  rw [← hEq]
  apply Q.minimal Z RZ BZ
  intro delta hd0
  have he : delta = gamma := Finset.mem_singleton.mp hd0
  subst delta
  exact hZ

end

section
open WP.V5.CutFillingCarrier
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.CarrierSourceExistence
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- Recover the minimal carrier for the actual projected primitive. -/
private theorem weak_sourcePiece_fullFilling_carrier
    (B : BorderedGeometry.{uB, vB}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface))
    (F : Finset (Classes.Primitive l.group))
    (hs : let := source_lift_free B.surface l
      ∀ a ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd : let := source_lift_free B.surface l
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    let Q := IntrinsicBoundary.intrinsicPiece l.group F z hz
        (source_lift_finite_area B.surface hc l) hs hd
    let S := sourcePiece B hc l Q
    ∀ alpha : S.model.curves.Primitive, FullFilling S.model S.boundary alpha →
      ¬SimpleTrace B (S.primitiveProjection alpha) ∧
      S.model.curves.trace alpha ⊆ intrinsicInterior S.model ∧
      MinimalCarrierImage B (S.primitiveProjection alpha) (S.point '' intrinsicInterior S.model) :=
          by
  classical
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  dsimp only
  intro alpha hFill
  let Q := IntrinsicBoundary.intrinsicPiece l.group F z hz
      (source_lift_finite_area B.surface hc l) hs hd
  let S := sourcePiece B hc l Q
  have hn := weak_fullFilling_ambient_nonsimple_and_interior B hc h l F hs hd z hz
    alpha.down ((WP.V5.CutFillingLift.lift_fullFilling_iff Q.model Q.boundary alpha.down).mp hFill)
  have hNS : ¬SimpleTrace B (S.primitiveProjection alpha) := by
    intro hsimp
    apply hn.2
    have hh := (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simpleTrace_iff B hc l
      (S.primitiveProjection alpha)).mp hsimp
    have hp : (primitiveEquiv B.surface hc B.curves l) (S.primitiveProjection alpha) =
        Q.primitiveProjection alpha.down :=
      (primitiveEquiv B.surface hc B.curves l).apply_symm_apply _
    rw [hp] at hh
    exact hh
  have hInterior : S.model.curves.trace alpha ⊆ intrinsicInterior S.model :=
    (WP.V5.CutFillingLift.lift_trace_interior_iff Q.model alpha).mpr hn.1
  have hContain : B.curves.trace (S.primitiveProjection alpha) ⊆
      S.point '' intrinsicInterior S.model :=
    WP.Critical.PantsCluster.intrinsicPiece_trace_subset_interior_image S alpha hInterior
  exact ⟨hNS, hInterior, weak_cut_filling_minimal_carrier B hc h l F hs hd z hz
    (S.primitiveProjection alpha) hNS alpha rfl hContain hFill⟩

end

section
open WP.V5.CutFillingCarrier
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift
open WP.V5.Stage1.PrimitiveNetwork WP.V5.Stage1.FinitePrimitive
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- The perimeter estimate on the actual finite-cut component. -/
theorem weak_sourcePiece_fullFilling_length_bounds
    (B : BorderedGeometry.{uB, vB}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) (F : Finset (Classes.Primitive l.group))
    (hs : let := source_lift_free B.surface l
      ∀ a ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd : let := source_lift_free B.surface l
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    let Q := IntrinsicBoundary.intrinsicPiece l.group F z hz
      (source_lift_finite_area B.surface hc l) hs hd
    ∀ α : Q.model.curves.Primitive, FullFilling Q.model Q.boundary α →
      boundaryLength Q.boundary ≤ 2 * Q.model.curves.length α ∧
        (Q.model.negativeEuler : ℝ) ≤ 2 * Q.model.curves.length α / Real.pi := by
  classical
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  dsimp only
  intro α hFill
  let Q := IntrinsicBoundary.intrinsicPiece l.group F z hz
    (source_lift_finite_area B.surface hc l) hs hd
  let S := sourcePiece B hc l Q
  let a : S.model.curves.Primitive := ULift.up α
  let γ := S.primitiveProjection a
  have hFillS : FullFilling S.model S.boundary a :=
    (WP.V5.CutFillingLift.lift_fullFilling_iff Q.model Q.boundary α).mpr hFill
  obtain ⟨hNS, _hI, hMin⟩ := weak_sourcePiece_fullFilling_carrier B hc h l F hs hd z hz a hFillS
  let R := actualNonsimpleSupport B hc l γ hNS
  let Y := R.piece
  let RS : IntrinsicRegionData B S := sourcePiece_region B hc l Q
    (RegionCompletion.intrinsicRegionData l.group F z hz hs hd
        (source_lift_finite_area B.surface hc l))
  let BS : IntrinsicBoundaryData B S := sourcePiece_boundaryData B hc l Q
    (IntrinsicBoundary.intrinsicBoundaryData l.group F z hz
        (source_lift_finite_area B.surface hc l) hs hd)
  have hYContains := R.contains γ (Finset.mem_singleton_self γ)
  have hImage : Y.point '' intrinsicInterior Y.model = S.point '' intrinsicInterior S.model := by
    apply Subset.antisymm
    · apply R.minimal S RS BS
      intro δ hδ
      obtain rfl := Finset.mem_singleton.mp hδ
      exact hMin.1
    · exact hMin.2 Y R.region R.boundary hYContains
  have hNonempty : (intrinsicInterior Y.model).Nonempty := by
    obtain ⟨p, hp⟩ := WP.Critical.ShortConfiguration.primitive_trace_nonempty B γ
    obtain ⟨q, hq, _⟩ := hYContains hp
    exact ⟨q, hq⟩
  obtain ⟨e⟩ := IntrinsicCompletion.same_actual_open_image_completion hc Y S hNonempty hImage
  let σ := IntrinsicCompletion.slotEquiv e
  let native := CoherentLift.primitiveEquiv B.surface hc B.curves l
  have hLabel (j : Fin Y.model.boundaries) :
      Y.primitiveProjection (Y.boundary.curve j) =
        S.primitiveProjection (S.boundary.curve (σ j)) := by
    apply native.injective
    apply primitive_trace_injective l.group
    apply Set.image_injective.mpr (sourceIsometry B.surface hc l).injective
    rw [primitiveEquiv_trace, primitiveEquiv_trace]
    exact IntrinsicCompletion.slotEquiv_ambient_trace e j
  have hPerimeter : boundaryLength Y.boundary = boundaryLength S.boundary := by
    calc
      _ = ∑ j : Fin Y.model.boundaries, S.model.curves.length (S.boundary.curve (σ j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Y.length_preserved, ← S.length_preserved, hLabel j]
      _ = _ := Equiv.sum_comp σ (fun j => S.model.curves.length (S.boundary.curve j))
  have hArea : Y.model.surface.area univ = S.model.surface.area univ :=
    R.region.area_image.symm.trans ((congrArg B.surface.area hImage).trans RS.area_image)
  have hEuler : (Y.model.negativeEuler : ℝ) = (S.model.negativeEuler : ℝ) := by
    have hAreaRe := congrArg ENNReal.toReal hArea
    rw [Y.model.gauss_bonnet, S.model.gauss_bonnet, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hAreaRe
    exact mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hAreaRe
  have hLen : B.curves.length γ = S.model.curves.length a := S.length_preserved a
  have hP := actualNonsimpleSupport_boundaryLength_le B hc l γ hNS
  change boundaryLength Y.boundary ≤ _ at hP
  rw [hPerimeter, hLen] at hP
  have hL := (NonsimpleArea.single_curve_piece_normalization B γ
    (NonsimpleArea.actualSingleCurvePieceData B hc l γ hNS)).2.2.2.1
  change Real.pi * (Y.model.negativeEuler : ℝ) / 2 ≤ B.curves.length γ at hL
  rw [hEuler, hLen] at hL
  refine ⟨hP, (le_div_iff₀ Real.pi_pos).mpr ?_⟩
  change (S.model.negativeEuler : ℝ) * Real.pi ≤ 2 * S.model.curves.length a
  linarith

end

end WP.V5.Spectral.RecordsProof
