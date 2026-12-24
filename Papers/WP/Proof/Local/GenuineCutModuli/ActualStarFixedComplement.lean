import Papers.WP.Proof.Local.GenuineCutModuli.ActualCanonicalBoundaryTransport
import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarTransportPeripheral

/-! Recover the complete original fixed-complement predicate for each labelled gluing. -/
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


open WP.V5.Local.CoreEndsDictionary
variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (hI : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "W₀" => actualCanonicalPositiveWPSource I hI
local notation "T₀" => actualCanonicalWPMulticurveTopology I hI
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I hI
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I hI
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I hI

local notation "G₀" => actualWeilPeterssonGeometryOfCohomologicalComparison I hI
local notation "J₀" => actualCanonicalWPCuts I hI

variable {g n k : ℕ} (o : PantsStarOrbit (actualCanonicalWPMulticurveTopology I hI) g n k)
  (hg : 2 ≤ g)
local notation "hs" => (show Stable g n by have := hg; unfold Stable; omega)
local notation "hc" => (AC).complete_domain
local notation "D₀" => (T₀).cut o.val
local notation "β₀" => actualCanonicalWPWindowCuspLabels I hI g n hs
local notation "S₀" => (W₀).typeData g n hs
local notation "WPPoint" w:max => ActualPoint (A) (hc) (β₀) (D₀) w

open WP.Critical.PantsCluster

set_option maxHeartbeats 2800000 in
-- Align the entire marked core with the canonical realization despite two different SL lifts.
theorem actual_star_reads_fixed_complement
    (J : ClassicalBorderedSlices (W₀)) (hn : 2 * k ≤ n) (x : PositiveOldLengths k)
    (e : PieceTuple (G := G₀) (D₀) x.val ≃ᵐ
      (G₀).Moduli g (n - k) (markedComplementLengths hn x))
    (he : labelledComplementMap (W₀) J o hg hn x e)
    (Y : (G₀).Moduli g (n - k) (markedComplementLengths hn x))
    {w : ℝ} (p : WPPoint w)
    (h : ActualMarkedWindowPieceAgreement (A) (hc) (W₀) J (β₀) (D₀)
      ((T₀).cut_stable o.val) w p ⟨x, e.symm Y⟩) :
    ReadsFixedWPComplement (AC) (J₀) (W₀) J o hg hn x Y
      ⟨p.1,((A).primitiveEquiv g n p.1).symm ∘ p.2.val.val,
        (actual_canonical_WP_window_descriptor_iff_orbit I hI hs o.val p.1 p.2.val).mp
          p.2.property⟩ := by
  have hβ : SourceLabelsAgree (A) (hc) (β₀) (W₀) hs := by
    obtain ⟨β,hβ⟩ := exists_actual_source_cusp_labels (A) (hc) (W₀) g n hs
    rwa [←original_star_window_labels I hI hg β hβ]
  obtain ⟨a,c,hc₀,τ,C,hτ,hp,hb,hj⟩ :=
    actual_window_star_readout (W₀) J o hg hn p hβ x e he Y h
  let V := actualPiece (A) (hc) (β₀) (D₀) w p c
  let v := (pantsOrbitLabelIso (T₀) o).vertexEquiv (0 : Fin (k+1))
  let κ := ((A).primitiveEquiv g n p.1).symm ∘ p.2.val.val
  let ht := (actual_canonical_WP_window_descriptor_iff_orbit I hI hs o.val p.1 p.2.val).mp
    p.2.property
  have hκ (i : Fin k) : (A).primitiveEquiv g n p.1 (κ i) = p.2.val.val i :=
    Equiv.apply_symm_apply _ _
  let F := (J₀).cut o.val p.1 κ ht
  let Z := F.piece v
  have hi : (interior V.model.surface.domain).Nonempty := by
    obtain ⟨z,hz⟩ := τ.property.core_interior_nonempty
    rw [show V.model.surface.domain = _ from C.domain_eq]
    let f := (IsometryEquiv.constSMul C.coordinate : ℍ ≃ᵢ ℍ).toHomeomorph
    exact ⟨_,(f.image_interior _).subset (mem_image_of_mem f hz)⟩
  have him := window_canonical_central_image o hg p a c hc₀ hi κ ht hκ F
    ((J₀).region o.val p.1 κ ht)
  obtain ⟨hq,Λ,K,_⟩ := actual_wp_piece_coordinate I hI hs o.val p.1 κ ht v
  obtain ⟨E,d,hE,hf⟩ := star_central_same_core ((hc) g n p.1) V Z C K hi hp hq him
  obtain ⟨r,hr⟩ := actual_wp_cuff_match I hI hs o.val p.1 κ ht v _ V.model C V.boundary E
  refine ⟨τ,E,E.coordinate,hτ,?_,?_,?_⟩
  · intro i
    obtain ⟨j,hji,hjc⟩ := hb i
    refine ⟨r j,?_,?_⟩
    · have htr := star_central_trace V Z C (E := E) hf (V.boundary.curve j)
      change V.primitiveProjection (V.boundary.curve j) = _ at hji
      rw [hr j,hji,F.boundary_eq,hκ] at htr
      by_contra hne
      have hd := p.2.val.property.2.2.1 i _ (Ne.symm hne)
      obtain ⟨z,hz⟩ := primitive_trace_nonempty ((A).model g n p.1) (p.2.val.val i)
      exact disjoint_left.mp hd hz (htr.subset hz)
    · have hClass := star_transport_cuff (V := V.model) (Z := Z.model) C E
        (V.boundary.curve j) _ hjc
      rw [hr j] at hClass
      exact hClass
  · intro z hz
    rw [E.point_projection z hz]
    apply hq
    rw [E.domain_eq]
    exact ⟨z,hz,rfl⟩
  · intro i j hji
    rw [hE]
    exact star_transport_cusp d C.coordinate _ (hj i j hji)

end WP.V5.Stage1.LiteralCutTransplant
