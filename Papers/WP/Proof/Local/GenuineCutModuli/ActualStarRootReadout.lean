import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarPieceReadout
import Papers.WP.Proof.Local.GenuineCutModuli.ActualOldLabelCases

/-! Physical readout on the actual intrinsic central component of a given ordered window. -/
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



open WP.V5.Stage1.OriginalMarkedCut WP.V5.Critical.DisjointPants
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.Stage1.TrueCutExpectation
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n k : ℕ} (hs : Stable g n)
  {β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group}
  {T : MulticurveTopology.{u, v, w, z} G H}
  (o : PantsStarOrbit T g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)
  {w₀ : ℝ} (p : ActualPoint A hc β (T.cut o.val) w₀)

local notation "B" => A.model g n p.1
local notation "D" => T.cut o.val
local notation "c₀" => (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k+1))
local notation "x₀" => actualLengths A hc β (D) w₀ p
local notation "Q" c:max => actualPiece A hc β (D) w₀ p c
local notation "Δ" => actualDescriptor A hc β (D) w₀ p
local notation "s₀" => (show Stable g n by have := hg; unfold Stable; omega)
open WP.V5.CompetingCuts WP.Critical.PantsCluster WP.Critical
open private old_label_of_length_reindex from
  Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCanonicalRelativeEnds

def windowStarReadout (x : PositiveOldLengths k)
    (Y : G.Moduli g (n - k) (markedComplementLengths hn x)) (V : IntrinsicPiece (B)) : Prop :=
  let st : Stable g (n - k) := by have := hg; unfold Stable; omega
  let S := W.typeData _ _ st
  let L := markedComplementLengths hn x
  let hr : k ≤ n - k := by omega
  ∃ (τ : BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (C : CoreCoordinateRealization V.model.surface (BorderedWP.markedImage τ)),
    (J.typeSource _ _ st).toOriginal L
      (activeBoundaryLengths_nonneg hr x.val (fun i => (x.property i).le))
      (BorderedWP.toModuli τ) = Y ∧
    (∀ z ∈ V.model.surface.domain, V.point (V.model.surface.project z) = (B).surface.project z) ∧
    (∀ i : Fin k, ∃ j, V.primitiveProjection (V.boundary.curve j) = p.2.val.val i ∧
      SameBoundaryDeckClass V.model.surface
        (V.model.curves.representative (V.boundary.curve j)).deck.val
        (C.coordinate * τ.val.hom (S.referencePeripheral.generator (Fin.castLE hr i)) *
          C.coordinate⁻¹)) ∧
    ∀ (i : Fin (n - k)) (j : {j : Fin n // (D).cuspVertex j = c₀}),
      (Fintype.equivFin ((D).Boundary c₀)).symm (pantsStarActualComplementLabels T o hn i) =
        Sum.inl j →
      SameBoundaryDeckClass (B).surface
        (pslToIsometryHom (((W.typeData g n (s₀)).sourceCusps p.1).peripheral.generator
          j.val : PSL2))
        (C.coordinate * τ.val.hom (S.referencePeripheral.generator i) * C.coordinate⁻¹)

set_option maxHeartbeats 1800000 in
-- Transport a single marked central slice. All actual cuffs and cusps use this same coordinate.
theorem actual_window_star_readout
    (hβ : SourceLabelsAgree A hc β W (s₀)) (x : PositiveOldLengths k)
    (e : PieceTuple (G := G) (D) x.val ≃ᵐ G.Moduli g (n - k) (markedComplementLengths hn x))
    (he : labelledComplementMap W J o hg hn x e)
    (Y : G.Moduli g (n - k) (markedComplementLengths hn x))
    (h : ActualMarkedWindowPieceAgreement A hc W J β (D) (T.cut_stable o.val) w₀ p ⟨x, e.symm Y⟩) :
    ∃ (a : (Δ).Isomorphism (D)) (c : Fin (Δ).components), a.vertexEquiv c = c₀ ∧
      windowStarReadout W J o hg hn p x Y (Q c) := by
  obtain ⟨hx,a,ha⟩ := h
  change x = x₀ at hx
  subst x
  let c := a.vertexEquiv.symm c₀
  have h₀ : a.vertexEquiv c = c₀ := a.vertexEquiv.apply_symm_apply _
  refine ⟨a,c,h₀,?_⟩
  have hw := window_labelled_component W J (s₀) (T.cut_stable o.val) p hβ a c (e.symm Y) (ha c)
  rw [h₀] at hw
  obtain ⟨ρ,C,hY,hp,hb,hj⟩ := hw
  obtain ⟨τ,d,hτ,hG,hd,hl⟩ := he.2 (e.symm Y) ρ hY
  obtain ⟨E,hE⟩ := star_change_core_group C hG
  refine ⟨τ,E,hτ.trans (e.apply_symm_apply Y),hp,?_,?_⟩
  · intro i
    let a₀ := pantsOrbitLabelIso T o
    let b : {b : Fin k × Fin 2 // (D).edgeVertex b = c₀} :=
      ⟨(i,if a₀.flip i then (0 : Fin 2).rev else 0),(a₀.edge_eq i 0).symm⟩
    obtain ⟨j,hj',hB⟩ := hb b
    refine ⟨j,hj',?_⟩
    rw [hE,hd]
    apply star_change_word_class ρ C (hl _)
    have hh : pantsStarActualComplementLabels T o hn (Fin.castLE (by omega : k ≤ n-k) i) =
        Fintype.equivFin ((D).Boundary c₀) (Sum.inr b) :=
      old_label_of_length_reindex _ c₀ _ _
        (pantsStarRelativeComplementLabels_lengths T o hn c₀ rfl) b
    rwa [hh]
  · intro i j hji
    rw [hE,hd]
    have hr := hj j
    have hidx := (congrArg (Fintype.equivFin ((D).Boundary c₀)) hji.symm).trans
      ((Fintype.equivFin _).apply_symm_apply _)
    rw [hidx] at hr
    have hi : (interior (Q c).model.surface.domain).Nonempty := by
      obtain ⟨z,hz⟩ := ρ.property.core_interior_nonempty
      rw [C.domain_eq]
      let f := (IsometryEquiv.constSMul C.coordinate : ℍ ≃ᵢ ℍ).toHomeomorph
      exact ⟨_,(f.image_interior _).subset (mem_image_of_mem f hz)⟩
    apply star_window_cusp_class (Q c) (hc g n p.1) hi hp hr
    apply star_change_word_class ρ C (hl i)
    exact ⟨1,Or.inl (by simp)⟩

end WP.V5.Stage1.LiteralCutTransplant
