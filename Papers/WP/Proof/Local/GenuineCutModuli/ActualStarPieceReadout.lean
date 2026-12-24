import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarCuspChange
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Orientation

/-! Decode each numbered half-side and every surviving original cusp on a real window. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.RandomGeometry WP.V5.GenuineChildCut WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z



open WP.V5.Stage1 WP.V5.Critical.DisjointPants
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.Stage1.TrueCutExpectation
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n k : ℕ} (hs : Stable g n)
  {β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group}
  {D : MulticurveCutData n k} (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  {w₀ : ℝ} (p : ActualPoint A hc β D w₀)

local notation "B" => A.model g n p.1
local notation "l₀" => chosenSourceLift (B).surface
local notation "x₀" => actualLengths A hc β D w₀ p
local notation "Q" c:max => actualPiece A hc β D w₀ p c
local notation "Δ" => actualDescriptor A hc β D w₀ p

def windowLabelledComponent (z : Fin D.components) (V : IntrinsicPiece (B))
    (y : PieceTuple (G := G) D (x₀).val) : Prop :=
  ∃ (ρ : PieceRepresentation W D st (x₀).val z)
    (C : CoreCoordinateRealization V.model.surface (BorderedWP.markedImage ρ)),
    (J.typeSource _ _ (st z)).toOriginal _ (cutLengthFace D (x₀) z).nonnegative
      (BorderedWP.toModuli ρ) = y z ∧
    (∀ t ∈ V.model.surface.domain, V.point (V.model.surface.project t) = (B).surface.project t) ∧
    (∀ b : {e : Fin k × Fin 2 // D.edgeVertex e = z}, ∃ j,
      V.primitiveProjection (V.boundary.curve j) = p.2.val.val b.val.1 ∧
      SameBoundaryDeckClass V.model.surface
        (V.model.curves.representative (V.boundary.curve j)).deck.val
        (C.coordinate * ρ.val.hom ((pieceReference W D st z).generator
          (Fintype.equivFin (D.Boundary z) (Sum.inr b))) * C.coordinate⁻¹)) ∧
    ∀ b : {i : Fin n // D.cuspVertex i = z},
      SameBoundaryDeckClass (B).surface
        (pslToIsometryHom (((W.typeData g n hs).sourceCusps p.1).peripheral.generator b.val : PSL2))
        (C.coordinate * ρ.val.hom ((pieceReference W D st z).generator
          (Fintype.equivFin (D.Boundary z) (Sum.inl b))) * C.coordinate⁻¹)

set_option maxHeartbeats 1200000 in
-- The two dependent end fibres are transported by the given descriptor isomorphism.
theorem window_labelled_component (hβ : SourceLabelsAgree A hc β W hs)
    (a : (Δ).Isomorphism D) (c : Fin (Δ).components)
    (y : PieceTuple (G := G) D (x₀).val)
    (h : ReindexedPieceIdentification A hc β D w₀ W J st p a c (y (a.vertexEquiv c))) :
    windowLabelledComponent W J hs st p (a.vertexEquiv c) (Q c) y := by
  obtain ⟨ρ,C,hY,_,hb,hj⟩ := h
  let h₀ := hc g n p.1
  let κ := nativeTuple (B) h₀ (l₀) p.2.val
  let hi := nativeTuple_injective (B) h₀ (l₀) p.2.val
  let hS := nativeTuple_simple (B) h₀ (l₀) p.2.val
  let hd := nativeTuple_disjoint (B) h₀ (l₀) p.2.val
  let e := OriginalMarkedCut.halfSideEquiv (B) h₀ (l₀) κ hi hS hd (β p.1) c
  refine ⟨ρ,C,hY,OriginalMarkedCut.pieceAt_project (B) h₀ (l₀) κ hi hS hd (β p.1) c,?_,?_⟩
  · intro b
    obtain ⟨b',rfl⟩ := (descriptorHalfSideFiberEquiv a c).surjective b
    obtain ⟨j,rfl⟩ := e.surjective b'
    refine ⟨j,?_,(hb j).2⟩
    exact (OriginalMarkedCut.boundary_eq (B) h₀ (l₀) κ hi hS hd (β p.1) c j).trans
      ((primitiveEquiv (B).surface h₀ (B).curves (l₀)).symm_apply_apply _)
  · intro b
    obtain ⟨b',rfl⟩ := (descriptorCuspFiberEquiv a c).surjective b
    exact star_cusp_from_native (hj b') (hβ p.1 b'.val)

end WP.V5.Stage1.LiteralCutTransplant
