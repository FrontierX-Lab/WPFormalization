import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairCutWP
import Papers.WP.Proof.Local.GenuineCutSupport.RootCovariance
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairWP

/-! Exact physical cut disintegration of the positive and negative parts
of the ordered intersecting/coincident pair observable. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.ReindexedCut WP.V5.ActualCutFibres WP.V5.CutSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open scoped MatrixGroups UpperHalfPlane ENNReal BigOperators

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) {g n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- The genuine cut root is incident to every cut edge, including loops. -/
def pairStarRoot {v r : ℕ} (E : MulticurveCutData v r) (c : Fin E.components) : Prop :=
  ∀ e : Fin r, ∃ b : Fin 2, E.edgeVertex (e,b) = c

private theorem pairStarRoot_equiv {E : MulticurveCutData n r} (a : D.Isomorphism E)
    (c : Fin D.components) :
    pairStarRoot D c ↔ pairStarRoot E (a.vertexEquiv c) := by
  refine ⟨all_edges_incident_transport a c,?_⟩
  intro h
  have h' := all_edges_incident_transport a.symm (a.vertexEquiv c) h
  simpa only [pairStarRoot,MulticurveCutData.Isomorphism.symm,Equiv.symm_apply_apply] using h'

open Classical in
/-- Test every child incident to each cutting geodesic. The postcomposition
chooses, in particular, either sign part of the same signed fibre. -/
def cutPairShapeObservable (f q : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ≥0∞)
    (p : CutModuli (W0 := W) (D := D) S st) : ℝ≥0∞ :=
  ∑ c : Fin D.components, if pairStarRoot D c then
    φ (cutPairSignedTest A hc W S D st f q T c p) else 0

theorem measurable_cutPairShapeObservable (f q : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hq : Measurable q) (hφ : Measurable φ) :
    Measurable (cutPairShapeObservable A hc W S D st f q T φ) := by
  classical
  apply Finset.measurable_sum
  intro c _
  by_cases h : pairStarRoot D c
  · simpa only [ite_eq_left h, Function.comp_def] using
      hφ.comp (measurable_cutPairSignedTest A hc W S D st f q T hf hq c)
  · simpa only [ite_eq_right h] using (measurable_const :
      Measurable (fun _ : CutModuli (W0 := W) (D := D) S st => (0 : ℝ≥0∞)))

theorem cutPairShapeObservable_invariant (f q : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ≥0∞) :
    InvariantObservable W S D st (cutPairShapeObservable A hc W S D st f q T φ) := by
  classical
  intro p p' h
  obtain ⟨_,a,ha⟩ := h
  have hValues (c : Fin D.components) :
      cutPairSignedTest A hc W S D st f q T c p =
        cutPairSignedTest A hc W S D st f q T (a.vertexEquiv c) p' := by
    obtain ⟨ρ,σ,k,hρ,hσ,hk,_⟩ := ha c
    rw [cut_pair_signed_test_of_representedBy A hc W S D st f q T p c ρ hρ,
      cut_pair_signed_test_of_representedBy A hc W S D st f q T p' (a.vertexEquiv c) σ hσ]
    exact nativeFullCorePairSignedMoment_conjugate f q T _ _ k hk
  unfold cutPairShapeObservable
  apply Fintype.sum_equiv a.vertexEquiv
  intro c
  rw [← pairStarRoot_equiv D a c, hValues c]

open Classical in
private theorem union_fibre_uniform_bound.{u', v'} (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : BorderedGeometry.{u', v'}) (_hB : B.surface.domain = univ)
      (_l : SL2Lift (sourceDeck B.surface)) (J : IntersectingPair B → Set B.surface.Point),
      (∀ p : IntersectingPair B, ∃ P : SupportingPieceData B {p.val.1.val,p.val.2.val},
        P.piece.point '' intrinsicInterior P.piece.model = J p) →
      ∀ (Y : Set B.surface.Point) (f q : ℝ → ℝ) (b₀ b₁ : ℝ), 0 ≤ b₀ → 0 ≤ b₁ →
        (∀ x, |f x| ≤ b₀) → (∀ x, |q x| ≤ b₁) → |unionPairFibre B J Y f q T| ≤ C*b₀*b₁ := by
  obtain ⟨C,hC,hBound⟩ := exists_bounded_actual_unionPairFibre.{u',v'} T hT
  refine ⟨C,hC,?_⟩
  intro B hB l J hJ Y f q b₀ b₁ hb₀ hb₁ hf hq
  obtain ⟨SP,J₀,hJ₀,hEstimate⟩ := hBound B hB l
  have hSame (p : IntersectingPair B) : J p = (J₀ p).val := by
    obtain ⟨U,hU⟩ := hJ p
    obtain ⟨V,hV⟩ := hJ₀ p
    exact hU.symm.trans ((supporting_pair_carrier_image_eq B p U V).trans hV)
  by_cases hY : ∃ p, J p = Y
  · obtain ⟨p,hp⟩ := hY
    rw [funext hSame, ← hp, hSame p]
    exact hEstimate (J₀ p) f q b₀ b₁ hb₀ hb₁ hf hq
  · have hFilter : (pairCatalogue B T).filter (fun p => J p = Y) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun p _ he => hY ⟨p,he⟩)
    simpa only [unionPairFibre,hFilter,Finset.sum_empty,abs_zero] using
      (show 0 ≤ C*b₀*b₁ by positivity)

variable (L₀ : ℝ)

open Classical in
/-- The original ambient sum over genuine ordered windows and incident
physical roots, with all terms read from the ambient union carrier. -/
def actualPairStarShapeSum
    (β : ∀ X : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (J : ∀ X : G.Moduli g n (fun _ => 0),
      IntersectingPair (A.model g n X) → Set (A.model g n X).surface.Point)
    (f q : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑' σ : Window (A.model g n X) r L₀,
    if h : Nonempty (MulticurveCutData.Isomorphism
      (descriptor (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface) (β X) σ) D)
    then
      let p : ActualPoint A hc β D L₀ := ⟨X,σ,h⟩
      ∑ c : Fin (actualDescriptor A hc β D L₀ p).components,
        if pairStarRoot (actualDescriptor A hc β D L₀ p) c then
          φ (unionPairFibre (A.model g n X) (J X)
            ((actualPiece A hc β D L₀ p c).point ''
              intrinsicInterior (actualPiece A hc β D L₀ p c).model)
            f q T) else 0
    else 0

set_option maxHeartbeats 3200000 in
-- The proof aligns actual windows, their marked children and the signed sum in the WP integral.
open Classical in
/-- Both sign parts of the same original ordered union-pair sum have the
literal twist-integrated original WP law. The geometric carrier, cusp
labels, actual marked child family and sign parts are all matched in Lean. -/
theorem actual_original_cut_pair_shape_wp
    (hg : WP.Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0))
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    let β := WP.V5.RawFibre.sourceCuspEquiv W g n hg
    ∃ J : ∀ X : G.Moduli g n (fun _ => 0),
        IntersectingPair (A.model g n X) → Set (A.model g n X).surface.Point,
      (∀ X p, ∃ P : SupportingPieceData (A.model g n X) {p.val.1.val,p.val.2.val},
        P.piece.point '' intrinsicInterior P.piece.model = J X p ∧
        P.piece.model.surface.area univ ≤ ENNReal.ofReal
          (2 * ((A.model g n X).curves.length p.val.1.val +
            (A.model g n X).curves.length p.val.2.val)) ∧
        boundaryLength P.piece.boundary ≤
          2 * ((A.model g n X).curves.length p.val.1.val +
            (A.model g n X).curves.length p.val.2.val)) ∧
      (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 < C ∧
        ∀ (X : G.Moduli g n (fun _ => 0)) (Y : Set (A.model g n X).surface.Point)
          (f q : ℝ → ℝ) (b₀ b₁ : ℝ), 0 ≤ b₀ → 0 ≤ b₁ →
          (∀ x, |f x| ≤ b₀) → (∀ x, |q x| ≤ b₁) →
          |unionPairFibre (A.model g n X) (J X) Y f q T| ≤ C*b₀*b₁) ∧
      ∀ (f q : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ≥0∞),
        Measurable f → Measurable q → Measurable φ →
        let Ψ := cutPairShapeObservable A hc W S D st f q T φ
        let V := actualPairStarShapeSum A hc D L₀ β J f q T φ
        Measurable V ∧
        Measurable (fun x : PositiveLengths r =>
          ∫⁻ Y : PieceTuple (G := G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) ∧
        (∫⁻ X, V X ∂G.wpMeasure g n (fun _ => 0)) =
          (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
            ∫⁻ x : PositiveLengths r in {x | ∀ e, x.val e ≤ L₀},
              (∫⁻ Y : PieceTuple (G := G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) *
                ∏ e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  intro β
  have hβ : SourceLabelsAgree A hc β W hg := WP.V5.RawFibre.sourceCuspEquiv_labels W g n hg
  obtain ⟨J,F,hJ,hD,hRead,_⟩ :=
    actual_original_cut_pair_wp_fibre_readout A hc W S D st L₀ β hg hβ h11 h20 hConn hEuler
  refine ⟨J,hJ,?_,?_⟩
  · intro T hT
    obtain ⟨C,hC,hBound⟩ := union_fibre_uniform_bound.{u,w} T hT
    refine ⟨C,hC,fun X => hBound (A.model g n X) (hc g n X)
      (chosenSourceLift (A.model g n X).surface) (J X) ?_⟩
    intro p
    obtain ⟨Q,hQ,_,_⟩ := hJ X p
    exact ⟨Q,hQ⟩
  intro f q T φ hf hq hφ Ψ V
  have hActual : trueShapeSum A hc β D L₀ W S st F Ψ = V := by
    funext X
    change trueShapeSum A hc β D L₀ W S st F Ψ X = actualPairStarShapeSum A hc D L₀ β J f q T φ X
    unfold trueShapeSum actualPairStarShapeSum
    apply tsum_congr
    intro σ
    split_ifs with h
    · let p : ActualPoint A hc β D L₀ := ⟨X,σ,h⟩
      obtain ⟨a,ha⟩ := hRead p
      change cutPairShapeObservable A hc W S D st f q T φ _ = _
      unfold cutPairShapeObservable
      symm
      apply Fintype.sum_equiv a.vertexEquiv
      intro c
      rw [pairStarRoot_equiv _ a c,ha c f q T]
    · rfl
  have hOut := hD Ψ (measurable_cutPairShapeObservable A hc W S D st f q T φ hf hq hφ)
    (cutPairShapeObservable_invariant A hc W S D st f q T φ)
  rw [hActual] at hOut
  exact hOut

end WP.V5.NSSecond
