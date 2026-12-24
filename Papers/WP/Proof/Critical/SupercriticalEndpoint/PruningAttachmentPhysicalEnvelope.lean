import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentAncestorTrace
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentRootCenterTotal
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentMomentEnvelope

/-! The orbit-sum envelope controls the very same Gram norm as (Q.14). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w z
open Set MeasureTheory
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.PruningAttachment

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.RandomGeometry.PlanarCut WP.V5.Stage1.ActualCoreMean
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Stage1.PruningRootCenteringDisjoint
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.PruningRetainedStarLower
open WP.V5.Stage1.NativeRetainedStar

private theorem ofReal_double_sum_filter {k : ℕ} (E H : Finset (Fin k))
    (p : Fin k × Fin k → Prop) [DecidablePred p] (w : Fin k × Fin k → ℝ)
    (hw : ∀ q, 0 ≤ w q) :
    ENNReal.ofReal (∑ f ∈ E, ∑ e ∈ H, if p (f, e) then w (f, e) else 0) =
      ∑ q ∈ (E ×ˢ H).filter p, ENNReal.ofReal (w q) := by
  rw [← Finset.sum_product E H (fun q => if p q then w q else 0),
    ← Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg]
  exact fun q _ => hw q

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (ho : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance envelopeDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance envelopeFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X κ ho)

set_option maxHeartbeats 600000 in
-- The actual mask masses, root component and conductances are shared by all three terms.
/-- The original Gram operator is controlled pointwise on the
non-nesting and central-mass event, including every caller SL lift. -/
theorem originalAttachmentGramNorm_le_wp_envelope (C : CollarGeometry G H T)
    (hg : 17 ≤ g) (hn : 1 ≤ n)
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (b τ δ : ℝ)
    (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hδ : δ ≤ b / 4) (hcollar : δ < 2 * Real.arsinh 1)
    (hlen : ∀ e, H.length (κ e) ≤ δ)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (κ e) = some ((T.cut o).cuspSet (U e)))
    (root : Fin (T.cut o).components) (hroot : ∀ e, root ∉ U e)
    (hM₀ : Real.pi * (n : ℝ) / 2 ≤ nativeRetainedRootMass A T AC o X κ l p U b τ) :
    let E := retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group F b) b τ
    let m := fun v => (nativeMaskedMeasure A T AC o X κ l p b v).real univ
    let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
    (∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) →
      ENNReal.ofReal (originalAttachmentGramNorm (T.cut o) U E
        (componentIndex (T.cut o) U E) m c) ≤ pruningAttachmentEnvelope T τ δ X := by
  classical
  dsimp only
  intro hnest
  let D := T.cut o
  let mask := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X κ l p U mask b τ
  let J := Finset.univ \ E
  let M₀ := nativeRetainedRootMass A T AC o X κ l p U b τ
  let m := fun v => (nativeMaskedMeasure A T AC o X κ l p b v).real univ
  let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
  let W := fun e => nativeSideMass A T AC o X κ l p (U e) mask
  let μ := fun i => ConvexDomain.canonicalArea (pieceGroup l.group F (p i))
    (pieceDomain l.group F (p i)) ((closedPieceAmbientMap l.group F (p i)) ⁻¹' mask)
  let hs := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀
    (physicalCut_simple A T AC o X κ ho)
  let hd := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀
    (physicalCut_disjoint A T AC o X κ ho)
  let finite := source_lift_finite_area (B).surface hc l
  have hlen' (i : Fin k) : H.length (κ i) < b := by
    linarith [H.length_pos (κ i), hlen i]
  have hF : ∀ d ∈ F, Classes.length l.group d < b := by
    intro d hd'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hd'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ i))) < b
    rw [primitiveEquiv_length, A.length_eq]
    exact hlen' i
  have hμ (i : Fin D.components) : μ i ≠ ⊤ :=
    ne_top_of_le_ne_top (finiteCutQuotientSurface l.group finite F hs hd (p i) (hp i)).finite_area
      (measure_mono (subset_univ _))
  have hm_eq (i : Fin D.components) : m i = (μ i).toReal :=
    nativeMaskedMeasure_mass A T AC o X κ l p b i
  have hm (i : Fin D.components) : 0 < m i := by
    rw [hm_eq]
    exact ENNReal.toReal_pos
      (actual_piece_trimmed_mass_pos l.group F hs hd (p i) (hp i) finite b hb hF hsmall).ne'
      (hμ i)
  have hc' (i : Fin k) : 0 < c i := div_pos (H.length_pos _)
    (fullResistance_pos _ (physicalTrimmingRadius_pos _ b (H.length_pos _) (hlen' i)))
  have hW (i : Fin k) : (∑ v ∈ U i, m v) = W i := by
    simp only [hm_eq]
    exact (ENNReal.toReal_sum (fun j _ => hμ j)).symm
  have hM : (∑ v ∈ Finset.univ \ E.biUnion U, m v) = M₀ := by
    simp only [hm_eq]
    rw [← centralHighVertices_eq_complement D U E (T.cut_connected o)
      hside root (fun e _ => hroot e)]
    exact native_retained_central_component_mass_eq A T AC Cuts o X κ ho l
      p hp hY U root b τ hF hside hroot hnest
  have htrace := originalAttachmentGramNorm_le_pair_trace D U E hside root hroot hnest m hm c hc'
  dsimp only at htrace
  simp only [mul_ite, mul_zero, mul_one] at htrace
  let w₁ (q : Fin k × Fin k) := (c q.1 / c q.2) * (W q.2 / W q.1) ^ 2
  let w₂ (q : Fin k × Fin k) := c q.1 / c q.2
  let w₃ (q : Fin k × Fin k) := (c q.1 / c q.2) * (W q.2 / M₀) ^ 2
  let F₁ := ∑ f ∈ E, ∑ e ∈ J, if U e ⊂ U f then w₁ (f, e) else 0
  let F₂ := ∑ f ∈ E, ∑ e ∈ J, if U f ⊂ U e then w₂ (f, e) else 0
  let F₃ := ∑ f ∈ E, ∑ e ∈ J, w₃ (f, e)
  have h₁ (q : Fin k × Fin k) : 0 ≤ w₁ q :=
    mul_nonneg (div_nonneg (hc' q.1).le (hc' q.2).le) (sq_nonneg _)
  have h₂ (q : Fin k × Fin k) : 0 ≤ w₂ q := div_nonneg (hc' q.1).le (hc' q.2).le
  have h₃ (q : Fin k × Fin k) : 0 ≤ w₃ q :=
    mul_nonneg (div_nonneg (hc' q.1).le (hc' q.2).le) (sq_nonneg _)
  have hF₁ : 0 ≤ F₁ := Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun e _ =>
    ite_nonneg (h₁ (f, e)) le_rfl
  have hF₂ : 0 ≤ F₂ := Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun e _ =>
    ite_nonneg (h₂ (f, e)) le_rfl
  have hF₃ : 0 ≤ F₃ := Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun e _ => h₃ (f, e)
  have hLeaf : ENNReal.ofReal F₁ ≤ 8 * allHighRetainedLeafStatistic T τ δ X := by
    rw [show ENNReal.ofReal F₁ = _ from
      ofReal_double_sum_filter E J (fun q => U q.2 ⊂ U q.1) w₁ h₁]
    exact actual_retained_leaf_trace_le_statistic T A AC Cuts o X κ ho l C hg
      p hp hY U b τ δ hb hδ hcollar hsmall hlen hside hgen hlabel
  have hAncestor : ENNReal.ofReal F₂ ≤ 2 * allHighRetainedAncestorStatistic T τ δ X := by
    rw [show ENNReal.ofReal F₂ = _ from
      ofReal_double_sum_filter E J (fun q => U q.1 ⊂ U q.2) w₂ h₂]
    exact actual_retained_ancestor_trace_le_statistic T A AC Cuts o X κ ho l C hg
      p hp hY U b τ δ hδ hcollar hlen hside hgen hlabel
  have hCenter : ENNReal.ofReal F₃ ≤ 32 *
      (disjointRootCenteringStatistic T τ δ X + allNestedRootCenterStatistic T true τ δ X +
        allNestedRootCenterStatistic T false τ δ X) := by
    have hf := ofReal_double_sum_filter E J (fun _ => True) w₃ h₃
    simp only [ite_true, Finset.filter_true] at hf
    rw [show ENNReal.ofReal F₃ = _ from hf]
    simpa only [add_comm, add_left_comm, add_assoc] using
      actual_retained_root_center_trace_le_statistics T A AC Cuts o X κ ho l C hg hn
        p hp hY U b τ δ hδ hcollar hlen hside hgen hlabel hM₀ root hroot
  have hrewrite₁ : (∑ f ∈ E, ∑ e ∈ J, if U e ⊂ U f then
      (c f / c e) * ((∑ v ∈ U e, m v) / (∑ v ∈ U f, m v)) ^ 2 else 0) = F₁ := by
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro e _
    change (if U e ⊂ U f then (c f / c e) *
      ((∑ v ∈ U e, m v) / (∑ v ∈ U f, m v)) ^ 2 else 0) =
      if U e ⊂ U f then w₁ (f, e) else 0
    rw [hW e, hW f] <;> rfl
  have hrewrite₃ : (∑ f ∈ E, ∑ e ∈ J, (c f / c e) * ((∑ v ∈ U e, m v) /
      (∑ v ∈ Finset.univ \ E.biUnion U, m v)) ^ 2) = F₃ := by
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro e _
    rw [hW e, hM] <;> rfl
  have htrace' : originalAttachmentGramNorm D U E (componentIndex D U E) m c ≤
      2 * F₁ + 2 * F₂ + 2 * F₃ := by
    rw [hrewrite₁, hrewrite₃] at htrace
    exact htrace
  refine (ENNReal.ofReal_le_ofReal htrace').trans ?_
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hnonneg₁ := mul_nonneg htwo hF₁
  have hnonneg₂ := mul_nonneg htwo hF₂
  have hnonneg₃ := mul_nonneg htwo hF₃
  rw [ENNReal.ofReal_add (add_nonneg hnonneg₁ hnonneg₂) hnonneg₃,
    ENNReal.ofReal_add hnonneg₁ hnonneg₂]
  simp only [ENNReal.ofReal_mul htwo, ENNReal.ofReal_ofNat]
  have hLeft : 2 * ENNReal.ofReal F₁ ≤ 64 * allHighRetainedLeafStatistic T τ δ X := by
    refine (mul_le_mul' (show (2 : ℝ≥0∞) ≤ 2 from le_rfl) hLeaf).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul' (by norm_num) le_rfl
  have hMid : 2 * ENNReal.ofReal F₂ ≤ 64 * allHighRetainedAncestorStatistic T τ δ X := by
    refine (mul_le_mul' (show (2 : ℝ≥0∞) ≤ 2 from le_rfl) hAncestor).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul' (by norm_num) le_rfl
  have hRight := mul_le_mul' (show (2 : ℝ≥0∞) ≤ 2 from le_rfl) hCenter
  apply (add_le_add (add_le_add hLeft hMid) hRight).trans
  unfold pruningAttachmentEnvelope
  simp only [mul_add, ← mul_assoc, show (2 : ℝ≥0∞) * 32 = 64 by norm_num,
    add_assoc, add_comm, add_left_comm, le_refl]

end WP.V5.Stage1.PruningAttachment
