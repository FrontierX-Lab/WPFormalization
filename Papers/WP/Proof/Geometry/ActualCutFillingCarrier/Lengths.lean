import Papers.WP.Proof.Geometry.ActualCutFillingCarrier.Source
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Normalization
import Papers.WP.Proof.Geometry.ActualIntrinsicCompletion.Completion
import Papers.WP.Proof.Topology.IntrinsicCompletion.SlotTransport
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Trace
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Perimeter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v w uB vB
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.CutFillingCarrier
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift
open WP.V5.Stage1.PrimitiveNetwork WP.V5.Stage1.FinitePrimitive
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- The true length bounds for a primitive literally filling a genuine
intrinsic cut component, with all of its original formal cuffs. -/
theorem sourcePiece_fullFilling_length_bounds
    {Psi : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Psi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W : ClassicalWPSource SB)
    (B : BorderedGeometry.{uB,vB}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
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
  obtain ⟨hNS, _hI, hMin⟩ := sourcePiece_fullFilling_carrier W B hc h l F hs hd z hz a hFillS
  let R := actualNonsimpleSupport B hc l γ hNS
  let Y := R.piece
  let RS : IntrinsicRegionData B S := sourcePiece_region B hc l Q
    (RegionCompletion.intrinsicRegionData l.group F z hz hs hd (source_lift_finite_area B.surface hc l))
  let BS : IntrinsicBoundaryData B S := sourcePiece_boundaryData B hc l Q
    (IntrinsicBoundary.intrinsicBoundaryData l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)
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

end WP.V5.CutFillingCarrier
