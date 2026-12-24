import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedBoundaryPermutation

/-! Transport the actual root without losing any of the reference peripheral words. -/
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


open WP.V5.Critical.DisjointPants

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
  {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n : ℕ} (st : Stable g n)

local notation "R" => (W.typeData g n st).reference
local notation "P" => (W.typeData g n st).referencePeripheral
local notation "B" => J.typeSource g n st

/-- The measured labelled relabelling allows propositionally equal surface types. -/
theorem labelled_slice_reindex {a b : ℕ} (st' : Stable a b) (h : g = a)
    (L : Fin n → ℝ) (M : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i) (hM : ∀ i, 0 ≤ M i)
    (σ : Fin b ≃ Fin n) (hσ : L ∘ σ = M) :
    let S := W.typeData a b st'
    ∃ e : G.Moduli g n L ≃ᵐ G.Moduli a b M,
      MeasurePreserving e (G.wpMeasure g n L) (G.wpMeasure a b M) ∧
      ∀ ρ : BorderedWP.MarkedRepresentation P L,
        ∃ (τ : BorderedWP.MarkedRepresentation S.referencePeripheral M)
          (d : Deck S.reference.val ≃* Deck (R).val),
        e ((B).toOriginal L hL (BorderedWP.toModuli ρ)) =
          (J.typeSource a b st').toOriginal M hM (BorderedWP.toModuli τ) ∧
        (BorderedWP.markedImage τ).val.group = (BorderedWP.markedImage ρ).val.group ∧
        (∀ u, τ.val.hom u = ρ.val.hom (d u)) ∧
        ∀ i, pslConjugateOrInverse ((P).generator (σ i)) (d
          (S.referencePeripheral.generator i)) := by
  have hb : b = n := Fin.equiv_iff_eq.mp ⟨σ⟩
  subst a b M
  exact labelled_slice_relabelling W J st L hL σ

variable {T : MulticurveTopology.{u, v, w, z} G H}
  {r : ℕ} (o : PantsStarOrbit T g n r) (hg : 2 ≤ g) (hn : 2 * r ≤ n) (x : PositiveOldLengths r)

local notation "D" => T.cut o.val
local notation "c₀" => (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (r+1))
local notation "LL" => (D).boundaryLengths x.val c₀
local notation "M₀" => markedComplementLengths hn x
local notation "sc" => T.cut_stable o.val c₀
local notation "sr" => (show Stable g (n-r) by unfold Stable; omega)

include hg in
/-- The resulting inverse can be used as the true one-complement gluing input. -/
theorem original_star_wp_equivalence :
    let U := W.typeData _ _ sc
    let V := W.typeData _ _ sr
    let hm := activeBoundaryLengths_nonneg (show r ≤ n-r by omega) x.val
      (fun i => (x.property i).le)
    ∃ e : PieceTuple (G := G) (D) x.val ≃ᵐ G.Moduli g (n-r) M₀,
      MeasurePreserving e (pieceWP (G := G) (D) x.val) (G.wpMeasure g (n-r) M₀) ∧
      ∀ (y : PieceTuple (G := G) (D) x.val)
        (ρ : BorderedWP.MarkedRepresentation U.referencePeripheral LL),
        (J.typeSource _ _ sc).toOriginal _ (cutLengthFace (D) x c₀).nonnegative
          (BorderedWP.toModuli ρ) = y c₀ →
        ∃ (τ : BorderedWP.MarkedRepresentation V.referencePeripheral M₀)
          (d : Deck V.reference.val ≃* Deck U.reference.val),
          (J.typeSource _ _ sr).toOriginal M₀ hm (BorderedWP.toModuli τ) = e y ∧
          (BorderedWP.markedImage τ).val.group = (BorderedWP.markedImage ρ).val.group ∧
          (∀ u, τ.val.hom u = ρ.val.hom (d u)) ∧
          ∀ i, pslConjugateOrInverse
            (U.referencePeripheral.generator (pantsStarActualComplementLabels T o hn i))
            (d (V.referencePeripheral.generator i)) := by
  have hG : (D).genus c₀ = g := by
    rw [(pantsOrbitLabelIso T o).genus_eq (0 : Fin (r+1))]
    simp [pantsCutGraph]
  have hL : LL ∘ pantsStarActualComplementLabels T o hn = M₀ := by
    exact pantsStarRelativeComplementLabels_lengths T o hn c₀ rfl x.val
  obtain ⟨q,hq,hμ⟩ := original_star_central_measure_equivalence W J o x
  obtain ⟨k,hk,hRep⟩ := labelled_slice_reindex W J sc sr hG LL M₀
    (cutLengthFace (D) x c₀).nonnegative
    (activeBoundaryLengths_nonneg (show r ≤ n-r by omega) x.val (fun i => (x.property i).le))
    (pantsStarActualComplementLabels T o hn) hL
  refine ⟨q.trans k,hk.comp hμ,fun y ρ hρ => ?_⟩
  obtain ⟨τ,d,ht,he,hu,hp⟩ := hRep ρ
  exact ⟨τ,d,ht.symm.trans (congrArg k (hρ.trans (hq y).symm)),he,hu,hp⟩

end WP.V5.Stage1.LiteralCutTransplant
