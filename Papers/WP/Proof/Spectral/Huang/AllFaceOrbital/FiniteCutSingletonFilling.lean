import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.FiniteCutSingletonHull
import Papers.WP.Proof.Local.ActualCutFillingPrimitive.Converse

/-! The actual topological FullFilling predicate on an original finite-cut
primitive is equivalent to the whole closed hull of the same lifted trace. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.AllFaceOrbital

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BoundaryWords
open WP.V5.Local.SupportConjugation WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift
open WP.V5.CutFillingPrimitive WP.V5.CutFillingNonsimple WP.V5.CutFillingLift
open WP.V5.CutFullSupport WP.V5.Stage1.CarrierSourceExistence
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)
  (B : BorderedGeometry.{uB, vB}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z ∈ cutOpen l.group F)
local notation "HF" => source_lift_finite_area B.surface hc l
local notation "Q" => IntrinsicBoundary.intrinsicPiece l.group F z hz HF hs hd
local notation "M" => OriginalBD.borderedGeometry l.group F z hz HF hs hd
local notation "R" => IntrinsicBoundary.boundaryRealization l.group F z hz HF hs hd
local notation "P" => originalPiece B hc l F hs hd z hz

include W0 h in
/-- This dictionary uses the full complemented disk/cusp/physical annulus
definition on the same actual original core and its same primitive trace. -/
theorem finiteCut_fullFilling_iff_graphHull (α : (M).curves.Primitive) :
    FullFilling M R α ↔ graphHullFillsDomain (M).surface ((M).curves.trace α) := by
  classical
  let a : (P).model.curves.Primitive := ULift.up α
  let γ := (P).primitiveProjection a
  have hTrace : toAmbient B hc l F hs hd z hz '' (M).curves.trace α = B.curves.trace γ := by
    rw [WP.Critical.PantsCluster.intrinsicPiece_trace_projection P a]
    have e : (P).model.curves.trace a = ULift.up '' (M).curves.trace α :=
      lift_trace_value (Q).model a
    rw [e,image_image]
    rfl
  have hF := (lift_fullFilling_iff (Q).model (Q).boundary α)
  have hMin := sourcePiece_fullFilling_iff_minimum B hc l F hs hd z hz W0 h a
  have hGraph := finiteCut_graph_hull_iff_interior l.group HF F hs hd z hz {α}
  have hC : carrier M {α} = (M).curves.trace α := by simp [carrier]
  rw [hC] at hGraph
  have hBridge (hI : (M).curves.trace α ⊆ intrinsicInterior M) :=
    (finiteCut_singleton_hull_iff_minimal B hc l F hs hd z hz γ
      ((M).curves.trace α) hI hTrace)
  constructor
  · intro hFill
    have hI := (fullFilling_ambient_nonsimple_and_interior W0 B hc h l F hs hd z hz α hFill).1
    have hF' : FullFilling (P).model (P).boundary a := hF.mpr hFill
    have hm : ¬SimpleTrace B γ ∧ MinimalCarrierImage B γ
        ((P).point '' intrinsicInterior (P).model) := hMin.mp hF'
    rw [originalPiece_image B hc l F hs hd z hz] at hm
    exact hGraph.mpr ((hBridge hI).mpr hm)
  · intro hFull
    have hHull := hGraph.mp hFull
    have hExist := hHull
    obtain ⟨x,⟨hx,hxTrace⟩,_⟩ := hExist
    have hI : (M).curves.trace α ⊆ intrinsicInterior M := by
      apply (primitiveTrace_interior_or_boundary M α).resolve_right
      intro hB
      have hi : (M).surface.project x ∈ intrinsicInterior M := ⟨x,hx,rfl⟩
      exact (Set.disjoint_left.mp (intrinsicInterior_disjoint_intrinsicBoundary M)) hi (hB hxTrace)
    have hm := (hBridge hI).mp hHull
    rw [←originalPiece_image B hc l F hs hd z hz] at hm
    exact hF.mp (hMin.mpr hm)

end WP.V5.AllFaceOrbital
