import Papers.WP.Proof.AlgebraicGeometry.ActualCommonNodalCanonicalMarkSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleMarkedChartFieldChange
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleExpansionContractionCoefficientChange
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionFieldOriginalMark

/-! The original canonical marked nodal contraction square after changing to its actual field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance actualFieldNodalComparisonNodeRing {B : Type} [CommRing B] (u w : B) :
    CommRing (OriginalRing u w) := inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

variable {B : Type} [CommRing B] (u w : B)

private abbrev NP := intrinsicSymmetricProj (OriginalRing u w)
  (Module.Dual (OriginalRing u w) (MarkedNodeIdeal u w))
private abbrev np := intrinsicSymmetricProj_toBase (OriginalRing u w)
  (Module.Dual (OriginalRing u w) (MarkedNodeIdeal u w))

/-- The genuine intrinsic original projectivization and the original expanded
node agree via their same actual graded incidence scheme. -/
def actualMarkedIntrinsicExpansionIso : NP u w ≅ expandedCurve u w :=
  markedNodeIntrinsicIncidenceIso u w ≪≫ (expandedIncidenceProjIso u w).symm

/-- The actual graded comparison does not change the contraction. -/
theorem actualMarkedIntrinsicExpansionIso_contracts :
    (actualMarkedIntrinsicExpansionIso u w).hom ≫ contraction u w = np u w := by
  let i := markedNodeIntrinsicIncidenceIso u w
  let j := expandedIncidenceProjIso u w
  change (i.hom ≫ j.inv) ≫ contraction u w = _
  rw [← expandedIncidenceProjIso_toOriginal]
  change (i.hom ≫ j.inv) ≫ j.hom ≫ markedNodeIncidenceProj_toOriginal u w = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact markedNodeIntrinsicIncidenceIso_over u w

variable {E X Y : Scheme.{0}} {c : E ⟶ X} {f : X ⟶ Y} {mark : Y ⟶ E}
  {v : Spec (CommRingCat.of B) ⟶ Y} (D : ActualCommonNodalMarkedProjComparison c f mark u w v)
  {K : Type} [Field K] (ρ : B →+* K)

private abbrev b := Spec.map (CommRingCat.ofHom ρ)
private abbrev n := Spec.map (CommRingCat.ofHom (originalCoefficientChange ρ u w))
private abbrev A := pullback D.node (n u w ρ)
private abbrev g := pullback.fst D.node (n u w ρ)
private abbrev m := originalEtaleChartCoefficientChange ρ u w D.node
private abbrev pA := m u w D ρ ≫ relativeAffineNodeProjection (ρ u * ρ w)
private abbrev Q := pullback D.ground (g u w D ρ)
private abbrev l := pullback.fst D.ground (g u w D ρ)
private abbrev k := pullback.snd D.ground (g u w D ρ)

variable {t : Spec (CommRingCat.of K) ⟶ Y} (ht : b ρ ≫ v = t)

include ht in
/-- The field comparison keeps the actual affine original and standard node
charts, both Cartesian contraction squares, and the common canonical marking. -/
theorem actualCanonicalNodalComparison_fieldChange :
    ∃ (a : A u w D ρ ⟶ pullback f t) (j : Q u w D ρ ⟶ pullback (c ≫ f) t)
      (d : Q u w D ρ ⟶ expandedCurve (ρ u) (ρ w)) (w₀ : Spec (CommRingCat.of K) ⟶ Q u w D ρ),
      Etale a ∧ Etale j ∧ Etale d ∧
      IsPullback j (k u w D ρ) (actualContractionBaseChange c f t) a ∧
      IsPullback d (k u w D ρ) (contraction (ρ u) (ρ w)) (m u w D ρ) ∧
      w₀ ≫ pullback.fst D.ground (g u w D ρ) = b ρ ≫ D.liftMark ∧
      (w₀ ≫ j) ≫ pullback.fst (c ≫ f) t = t ≫ mark ∧
      (w₀ ≫ j) ≫ pullback.snd (c ≫ f) t = 𝟙 _ ∧
      (w₀ ≫ k u w D ρ) ≫ m u w D ρ =
        Spec.map (CommRingCat.ofHom (originalMark (ρ u) (ρ w)).toRingHom) ∧
      (w₀ ≫ d) ≫ expandedProjection (ρ u) (ρ w) = 𝟙 _ ∧
      (w₀ ≫ d) ≫ expandedCoefficientChange ρ u w =
        b ρ ≫ markedNodeIntrinsicProjCanonicalMark u w ≫ (actualMarkedIntrinsicExpansionIso u w).hom := by
  let : Etale v := D.baseEtale
  let : Etale D.old := D.oldEtale
  let : Etale D.node := D.nodeEtale
  let G := g u w D ρ
  let N := m u w D ρ
  let P := pA u w D ρ
  let L := l u w D ρ
  let J := k u w D ρ
  let : Etale N := inferInstanceAs (Etale (originalEtaleChartCoefficientChange ρ u w D.node))
  have hA : IsPullback G P D.coefficient (b ρ) := by
    have h := originalEtaleChartCoefficientChange_ground_isPullback ρ u w D.node
    rwa [D.node_over] at h
  obtain ⟨a₀, ha₀, ha₁, ha₂⟩ := actualEtale_originalChart_fieldChange D.old f D.coefficient v
    D.old_over t (b ρ) ht
  let a := hA.isoPullback.hom ≫ a₀
  let : Etale a₀ := ha₀
  let : Etale a := inferInstance
  have ha₁' : a ≫ pullback.fst f t = G ≫ D.old := by
    rw [Category.assoc, ha₁, ← Category.assoc, hA.isoPullback_hom_fst]
  have ha₂' : a ≫ pullback.snd f t = P := by
    rw [Category.assoc, ha₂, hA.isoPullback_hom_snd]
  have hLeft := (IsPullback.of_hasPullback D.ground G).paste_horiz D.left_cartesian
  rw [← ha₁'] at hLeft
  let hField := actualContractionBaseChange_isPullback c f t
  let j := hField.lift (L ≫ D.left) (J ≫ a) (hLeft.w.trans (Category.assoc _ _ _).symm)
  have hj₀ : j ≫ pullback.fst (c ≫ f) t = L ≫ D.left := hField.lift_fst _ _ _
  have hj₁ : j ≫ actualContractionBaseChange c f t = J ≫ a := hField.lift_snd _ _ _
  have hjCart : IsPullback j J (actualContractionBaseChange c f t) a := (hj₀ ▸ hLeft).of_right hj₁ hField
  let : Etale j := MorphismProperty.of_isPullback (P := @Etale) hjCart.flip inferInstance
  let e := actualMarkedIntrinsicExpansionIso u w
  have hE : IsPullback e.hom (np u w) (contraction u w) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [actualMarkedIntrinsicExpansionIso_contracts, Category.comp_id]⟩
  have hRight := (IsPullback.of_hasPullback D.ground G).paste_horiz (D.right_cartesian.paste_horiz hE)
  rw [Category.comp_id D.node, pullback.condition (f := D.node) (g := n u w ρ)] at hRight
  let hStd := expandedCoefficientChange_contraction_isPullback ρ u w
  let d := hStd.lift (L ≫ D.right ≫ e.hom) (J ≫ N) (hRight.w.trans (Category.assoc _ _ _).symm)
  have hd₀ : d ≫ expandedCoefficientChange ρ u w = L ≫ D.right ≫ e.hom := hStd.lift_fst _ _ _
  have hd₁ : d ≫ contraction (ρ u) (ρ w) = J ≫ N := hStd.lift_snd _ _ _
  have hdCart : IsPullback d J (contraction (ρ u) (ρ w)) N := (hd₀ ▸ hRight).of_right hd₁ hStd
  let : Etale d := MorphismProperty.of_isPullback (P := @Etale) hdCart.flip inferInstance
  let hA' := hA.flip
  let s := hA'.lift (𝟙 _) (b ρ ≫ D.sectionOnChart) (by
    rw [Category.id_comp, Category.assoc, D.section_over, Category.comp_id])
  have hs₀ : s ≫ G = b ρ ≫ D.sectionOnChart := hA'.lift_snd _ _ _
  have hs₁ : s ≫ P = 𝟙 _ := hA'.lift_fst _ _ _
  let hQ := IsPullback.of_hasPullback D.ground G
  let w₀ := hQ.lift (b ρ ≫ D.liftMark) s (by rw [Category.assoc, D.lift_ground, hs₀])
  have hw₀ : w₀ ≫ L = b ρ ≫ D.liftMark := hQ.lift_fst _ _ _
  have hw₁ : w₀ ≫ J = s := hQ.lift_snd _ _ _
  let τ := Spec.map (CommRingCat.ofHom (originalMark (ρ u) (ρ w)).toRingHom)
  have hτ : τ ≫ relativeAffineNodeProjection (ρ u * ρ w) = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (originalMark (ρ u) (ρ w)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (OriginalRing (ρ u) (ρ w)))) = _
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (originalMark (ρ u) (ρ w)).commutes))
  have hN : (b ρ ≫ D.sectionOnChart) ≫ D.node = τ ≫ n u w ρ := by
    rw [Category.assoc, D.node_section]
    change Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom) =
      Spec.map (CommRingCat.ofHom (originalMark (ρ u) (ρ w)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (originalCoefficientChange ρ u w))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      originalMark_coefficientChange]
  let hNode := IsPullback.of_hasPullback D.node (n u w ρ)
  let s' := hNode.lift (b ρ ≫ D.sectionOnChart) τ hN
  have hs'₀ : s' ≫ G = b ρ ≫ D.sectionOnChart := hNode.lift_fst _ _ _
  have hs'₁ : s' ≫ N = τ := hNode.lift_snd _ _ _
  have hs'P : s' ≫ P = 𝟙 _ := by
    change s' ≫ N ≫ relativeAffineNodeProjection (ρ u * ρ w) = _
    rw [← Category.assoc, hs'₁, hτ]
  have hSS : s = s' := hA'.hom_ext (hs₁.trans hs'P.symm) (hs₀.trans hs'₀.symm)
  have hsN : s ≫ N = τ := hSS ▸ hs'₁
  refine ⟨a, j, d, w₀, inferInstance, inferInstance, inferInstance, hjCart, hdCart, hw₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hj₀, ← Category.assoc, hw₀, Category.assoc, D.left_mark, ← Category.assoc, ht]
  · rw [Category.assoc, ← actualContractionBaseChange_snd c f t, ← Category.assoc j, hj₁,
      Category.assoc, ha₂', ← Category.assoc, hw₁, hs₁]
  · rw [hw₁, hsN]
  · change (w₀ ≫ d) ≫ contraction (ρ u) (ρ w) ≫ relativeAffineNodeProjection (ρ u * ρ w) = _
    rw [Category.assoc, ← Category.assoc d, hd₁, Category.assoc, ← Category.assoc w₀, hw₁]
    exact hs₁
  · rw [Category.assoc, hd₀, ← Category.assoc w₀ L, hw₀, Category.assoc,
      ← Category.assoc D.liftMark, D.right_mark]

end WP.AlgebraicGeometry.MarkedCurves
