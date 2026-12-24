import Papers.WP.Proof.Geometry.ActualCutFillingCarrier.Lengths
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.IntrinsicFibreCount
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.IntrinsicPieceModel
import Papers.WP.Proof.Local.BorderedSource.OneCuffCoreInvariance
import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.CrossUniverseFilling

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
universe u v w uN vN
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Spectral.ActualTraceReview
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral.NativeCoreRouting
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Stage1
open WP.V5.Stage1.CoherentLift WP.V5.CutFillingCarrier
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.CompleteFiniteType

def completeSourceLift (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) :
    SL2Lift (sourceDeck (completeBorderedGeometry Δ hf).surface) where
  group := Δ
  equivalence := (deckEquiv Δ).trans (sourceDeckEquiv (completeBorderedGeometry Δ hf).surface).symm
  projects a := by
    apply pslToIsometryHom_injective
    apply IsometryEquiv.ext
    intro x
    let S := (completeBorderedGeometry Δ hf).surface
    let g : S.Γ := deckEquiv Δ a
    let b := (sourceDeckEquiv S).symm g
    change (a : SL(2, ℝ)) • x = (b : PSL2) • x
    rw [← sourceDeckEquiv_action S b x]
    have h : sourceDeckEquiv S b = g := (sourceDeckEquiv S).apply_symm_apply g
    rw [h]
    rfl

private theorem original_cut_filling_lengths_of_native
    {Psi : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Psi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W : ClassicalWPSource SB)
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
    (hs : ∀ a ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ a).axis)
      (Ico 0 (Classes.length Δ a)))
    (hd : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace Δ a) (Classes.trace Δ b))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    let Q := IntrinsicBoundary.intrinsicPiece Δ F z hz hf hs hd
    ∀ α : Q.model.curves.Primitive, FullFilling Q.model Q.boundary α →
      boundaryLength Q.boundary ≤ 2 * Q.model.curves.length α ∧
        (Q.model.negativeEuler : ℝ) ≤ 2 * Q.model.curves.length α / Real.pi := by
  let B := completeBorderedGeometry Δ hf
  let l := completeSourceLift Δ hf
  let hc : B.surface.domain = univ := rfl
  let h : DeckRegularity B.surface :=
    ⟨CollarLifted.actual_sourceDeck_discrete B.surface, CollarLifted.actual_sourceDeck_torsionFree B.surface⟩
  exact sourcePiece_fullFilling_length_bounds W B hc h l F hs hd z hz

variable {Γ : SurfaceGroup} {N : BorderedGeometry.{uN,vN}}
  (N₀ : CoreCoordinateRealization N.surface Γ)

private theorem native_cut_boundary_labels
    (R : BoundaryRealization N)
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
    (hs : ∀ a ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ a).axis)
      (Ico 0 (Classes.length Δ a)))
    (hd : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace Δ a) (Classes.trace Δ b))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (M₀ : CoreCoordinateRealization
      (OriginalBD.borderedGeometry Δ F z hz hf hs hd).surface Γ) :
    let M := OriginalBD.borderedGeometry Δ F z hz hf hs hd
    let S := IntrinsicBoundary.boundaryRealization Δ F z hz hf hs hd
    let e := sameMarkedCorePrimitiveEquiv (B := N) (D := M) N₀ M₀
    ∃ jmap : Fin N.boundaries ↪ Fin M.boundaries,
      ∀ j, e (R.curve j) = S.curve (jmap j) := by
  dsimp only
  let M := OriginalBD.borderedGeometry Δ F z hz hf hs hd
  let S := IntrinsicBoundary.boundaryRealization Δ F z hz hf hs hd
  let e := sameMarkedCorePrimitiveEquiv (B := N) (D := M) N₀ M₀
  let L := pieceGroup Δ F z
  let K := pieceDomain Δ F z
  let hi := pieceDomain_invariant Δ F z
  let hc := pieceDomain_closed Δ F z
  let hg := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  let i := IntrinsicBoundary.physicalIndex Δ F z hz hf hs hd
  have hBoundary : (M₀.point ∘ N₀.point.symm) '' intrinsicBoundary N = intrinsicBoundary M := by
    rw [← N₀.image_marked_core_boundary, ← M₀.image_marked_core_boundary, image_image]
    simp
  have hTrace (j : Fin N.boundaries) : M.curves.trace (e (R.curve j)) ⊆ intrinsicBoundary M := by
    rw [(sameMarkedCorePrimitiveEquiv_length_trace N₀ M₀ (R.curve j)).2, ← hBoundary, ← R.cover]
    exact image_mono (subset_iUnion (fun k => N.curves.trace (R.curve k)) j)
  let β (j : Fin N.boundaries) : BoundaryPrimitiveClass L K :=
    ⟨e (R.curve j), by
      intro p hp
      rw [← finiteCutTrace_values Δ hf F hs hd z hz] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have h := hTrace j hq
      rw [IntrinsicBoundary.intrinsicBoundary_eq Δ F z hz hf hs hd] at h
      exact h⟩
  let jmap (j : Fin N.boundaries) := i.symm (boundaryClassComponent L K hi hc (β j))
  have hLabel (j : Fin N.boundaries) : e (R.curve j) = S.curve (jmap j) := by
    have he : β j = IntrinsicBoundary.componentPrimitive Δ F z hz hs hd (i (jmap j)) := by
      apply boundaryClassComponent_injective L K hi hc hg
      rw [IntrinsicBoundary.componentPrimitive_component]
      exact (i.apply_symm_apply _).symm
    exact congrArg Subtype.val he
  refine ⟨⟨jmap, ?_⟩, hLabel⟩
  intro j k hjk
  apply R.injective
  apply e.injective
  rw [hLabel, hLabel, hjk]

include N₀ in
private theorem sameCore_filling_lengths_of_cut
    {Psi : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Psi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W : ClassicalWPSource SB)
    (R : BoundaryRealization N)
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hE : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
    (hS : ∀ a ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ a).axis)
      (Ico 0 (Classes.length Δ a)))
    (hD : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace Δ a) (Classes.trace Δ b))
    (o : ℍ) (hO : o ∈ cutOpen Δ F)
    (M₀ : CoreCoordinateRealization (OriginalBD.borderedGeometry Δ F o hO hE hS hD).surface Γ)
    (α : N.curves.Primitive) (hFill : FullFilling N R α) :
    boundaryLength R ≤ 2 * N.curves.length α ∧
      (N.negativeEuler : ℝ) ≤ 2 * N.curves.length α / Real.pi := by
  let M := OriginalBD.borderedGeometry Δ F o hO hE hS hD
  let S := IntrinsicBoundary.boundaryRealization Δ F o hO hE hS hD
  let e := sameMarkedCorePrimitiveEquiv (B := N) (D := M) N₀ M₀
  let := metricSpaceFromSpecification Γ N₀.geometry
  let point := (N₀.pointIsometry.symm.trans M₀.pointIsometry).toHomeomorph
  obtain ⟨jmap, hJ⟩ := native_cut_boundary_labels N₀ R Δ hE F hS hD o hO M₀
  have hTr (c : N.curves.Primitive) : point '' N.curves.trace c = M.curves.trace (e c) :=
    (sameMarkedCorePrimitiveEquiv_length_trace N₀ M₀ c).2.symm
  have hFill₀ : FullFilling M S (e α) := by
    refine fullFilling_of_homeomorph_trace_across point R S jmap (fun j => ?_) α (e α) (hTr α) hFill
    rw [hTr, hJ]
  have hL : boundaryLength S ≤ 2 * M.curves.length (e α) ∧
      (M.negativeEuler : ℝ) ≤ 2 * M.curves.length (e α) / Real.pi :=
    original_cut_filling_lengths_of_native W Δ hE F hS hD o hO (e α) hFill₀
  have hsum : boundaryLength R ≤ boundaryLength S := by
    unfold boundaryLength
    calc
      (∑ j, N.curves.length (R.curve j)) = ∑ j, M.curves.length (S.curve (jmap j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← hJ j]
        exact (sameMarkedCorePrimitiveEquiv_length_trace N₀ M₀ (R.curve j)).1.symm
      _ = ∑ j ∈ Finset.univ.map jmap, M.curves.length (S.curve j) :=
        (Finset.sum_map (Finset.univ : Finset (Fin N.boundaries)) jmap
          (fun j : Fin M.boundaries => M.curves.length (S.curve j))).symm
      _ ≤ ∑ j, M.curves.length (S.curve j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ =>
          (M.curves.representative (S.curve j)).period_pos.le)
  have hLen := (sameMarkedCorePrimitiveEquiv_length_trace N₀ M₀ α).1
  have hEuler := sameMarked_negativeEuler_eq N₀ M₀
  refine ⟨?_, ?_⟩
  · calc
      boundaryLength R ≤ boundaryLength S := hsum
      _ ≤ 2 * M.curves.length (e α) := hL.1
      _ = 2 * N.curves.length α := congrArg (2 * ·) hLen
  · calc
      (N.negativeEuler : ℝ) = (M.negativeEuler : ℝ) := hEuler
      _ ≤ 2 * M.curves.length (e α) / Real.pi := hL.2
      _ = 2 * N.curves.length α / Real.pi := congrArg (fun t : ℝ => 2 * t / Real.pi) hLen

include N₀ in
theorem native_complete_core_filling_lengths
    {Psi : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Psi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W : ClassicalWPSource SB)
    (R : BoundaryRealization N) (l : SL2Lift (Deck Γ)) :
    letI := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    letI := CoherentLift.lift_discrete (Deck Γ) l
    letI := CoherentLift.lift_free (Deck Γ) l
    let K := CoreCover.coreDomain (Deck Γ)
    ∀ (o : ℍ) (_ho : o ∈ interior K) (_hgeo : LocallyGeodesicBoundary K)
      (_hB : IsCompact (boundary l.group K))
      (_hf : OrbitSurface.area l.group (imageDomain l.group K) ≠ ⊤),
      ∀ α : N.curves.Primitive, FullFilling N R α →
        boundaryLength R ≤ 2 * N.curves.length α ∧
          (N.negativeEuler : ℝ) ≤ 2 * N.curves.length α / Real.pi := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.lift_free (Deck Γ) l
  dsimp only
  intro o ho hgeo hB hf α hFill
  let K := CoreCover.coreDomain (Deck Γ)
  let hi := FGCore.core_invariant (Deck Γ) l
  let hc := CoreCover.coreDomain_closed (Deck Γ)
  let hv := CoreCover.coreDomain_convex (Deck Γ)
  let Δ := wallEvenSL l.group K o ho
  let := wallEvenSL_discrete l.group K hi hc hv hgeo o ho
  let := wallEvenSL_free l.group K hi hc hv hgeo o ho
  let F := CoreDoubleSeam.seamClasses l.group K hi hc hv hgeo o ho hB
  let hO := CoreDoubleSeam.interior_subset_cutOpen l.group K hi hc hv hgeo o ho hB ho
  let hE := CoreCatalogue.even_finite_area l.group K hi hc hv hgeo o ho hf
  let hS := CoreDoubleSeam.seamClasses_simple l.group K hi hc hv hgeo o ho hB
  let hD := CoreDoubleSeam.seamClasses_disjoint l.group K hi hc hv hgeo o ho hB
  let Q := IntrinsicBoundary.intrinsicPiece Δ F o hO hE hS hD
  let M := Q.model
  have hEq := CoreDoubleSeam.borderedGeometry_surface l.group K hi hc hv hgeo o ho hB hf
  let M₀ : CoreCoordinateRealization M.surface Γ := by
    rw [show M.surface = _ from hEq]
    exact canonicalCoreCoordinates Γ l N₀.geometry ⟨o, ho⟩ hgeo hf
  exact sameCore_filling_lengths_of_cut N₀ W R Δ hE F hS hD o hO M₀ α hFill

end WP.V5.Spectral.ActualTraceReview
