import Papers.WP.Proof.Local.TwoRootLeadingWeighted.Measure
import Papers.WP.Proof.Local.TwoRootLeadingWeighted.Rebase
import Papers.WP.Proof.Combinatorics.TwoRootLeading.Exhaustive

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators ENNReal
namespace WP.V5.Stage1.TwoRootWeighted
open Set MeasureTheory WP.External WP.V5.Local WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
open WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.TwoRootLeading
open WP.V5.SourceSlotRealization WP.V5.Spectral

/-- Each actual leading entry has exactly one ordered pair of attachment
slots, so variable weights retain their exact multiplicity. -/
theorem leading_weighted_sum_eq (k1 k2 : ℕ) (w : Fin k1 × Fin k2 → ℝ≥0∞) :
    (∑ a : LeadingIndex k1 k2, w (encode a)) =
      ∑ i : Fin k1, ∑ j : Fin k2, w (i,j) :=
  (Equiv.sum_comp (leadingAttachmentEquiv k1 k2) w).trans (Fintype.sum_prod_type w)

theorem leading_weighted_sum_le (k1 k2 : ℕ) (w : Fin k1 × Fin k2 → ℝ≥0∞) :
    (∑ a : LeadingIndex k1 k2, w (encode a)) ≤
      ∑ i : Fin k1, ∑ j : Fin k2, w (i,j) :=
  (leading_weighted_sum_eq k1 k2 w).le

/-- Genuine change of variables and Fubini on each original physical
pattern; the independent Lebesgue Jacobian occurs ONCE. -/
theorem candidate_integral_factorization {k1 k2 : ℕ} (x : LeadingIndex k1 k2)
    (W : ℝ) (w0 : PositiveLengths k1→Fin k1→ℝ≥0∞)
    (w1 : PositiveLengths k2→Fin k2→ℝ≥0∞)
    (hw0 : ∀i,Measurable (fun L=>w0 L i)) (hw1 : ∀i,Measurable (fun L=>w1 L i)) :
    (∫⁻y : PositiveLengths (Fintype.card x.1.val.Edge),
      w0 (firstSourceLengths x.1.val y) (encode x).1 *
      w1 (secondSourceLengths x.1.val y) (encode x).2 * ∏e,ENNReal.ofReal (y.val e)
        ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card x.1.val.Edge) W)) =
    (∫⁻L : PositiveLengths k1,w0 L (encode x).1*∏i,ENNReal.ofReal (L.val i)
      ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
    (∫⁻L : PositiveLengths k2,w1 L (encode x).2*∏i,ENNReal.ofReal (L.val i)
      ∂positiveLengthMeasure.restrict (physicalBox k2 W)) := by
  let := positive_measure_sigmaFinite k1
  let := positive_measure_sigmaFinite k2
  have hp := candidate_pairs_empty x.1.val x.2.val x.2.property
  let f0 : PositiveLengths k1→ℝ≥0∞ := fun L=>w0 L (encode x).1*∏i,ENNReal.ofReal (L.val i)
  let f1 : PositiveLengths k2→ℝ≥0∞ := fun L=>w1 L (encode x).2*∏i,ENNReal.ofReal (L.val i)
  have hm0 : Measurable f0 := by
    apply (hw0 _).mul
    exact Finset.measurable_prod _ (fun i _=>
      ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_subtype_coe))
  have hm1 : Measurable f1 := by
    apply (hw1 _).mul
    exact Finset.measurable_prod _ (fun i _=>
      ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_subtype_coe))
  calc
    _ = ∫⁻y : PositiveLengths (Fintype.card x.1.val.Edge),
      f0 (firstSourceLengths x.1.val y)*f1 (secondSourceLengths x.1.val y)
        ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card x.1.val.Edge) W) := by
      apply lintegral_congr
      intro y
      rw [actual_jacobian_split x.1.val hp y]
      dsimp [f0,f1]
      ac_rfl
    _ = ∫⁻z : PositiveLengths k1×PositiveLengths k2,f0 z.1*f1 z.2
        ∂((positiveLengthMeasure (r:=k1)).restrict (physicalBox k1 W)).prod
          ((positiveLengthMeasure (r:=k2)).restrict (physicalBox k2 W)) :=
      (actual_joint_box_measurePreserving x.1.val hp W).lintegral_comp_emb
        (actual_joint_measurableEmbedding x.1.val hp) (fun z=>f0 z.1*f1 z.2)
    _ = _ := lintegral_prod_mul hm0.aemeasurable hm1.aemeasurable

/-- Rebase the actual joint length box and sum every ordered pair of
attachments exactly once. The original product has coefficient one. -/
theorem leading_integrals_eq_product {k1 k2 : ℕ}
    (W : ℝ) (w0 : PositiveLengths k1→Fin k1→ℝ≥0∞)
    (w1 : PositiveLengths k2→Fin k2→ℝ≥0∞)
    (hw0 : ∀i,Measurable (fun L=>w0 L i)) (hw1 : ∀i,Measurable (fun L=>w1 L i)) :
    (∑x : LeadingIndex k1 k2,
      ∫⁻y : PositiveLengths (Fintype.card x.1.val.Edge),
        w0 (firstSourceLengths x.1.val y) (encode x).1 *
        w1 (secondSourceLengths x.1.val y) (encode x).2 * ∏e,ENNReal.ofReal (y.val e)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card x.1.val.Edge) W)) =
    (∑s : Fin k1,∫⁻L : PositiveLengths k1,w0 L s*∏i,ENNReal.ofReal (L.val i)
      ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
    (∑s : Fin k2,∫⁻L : PositiveLengths k2,w1 L s*∏i,ENNReal.ofReal (L.val i)
      ∂positiveLengthMeasure.restrict (physicalBox k2 W)) := by
  simp_rw [candidate_integral_factorization _ W w0 w1 hw0 hw1]
  have h := leading_weighted_sum_eq k1 k2 (fun s=>
    (∫⁻L : PositiveLengths k1,w0 L s.1*∏i,ENNReal.ofReal (L.val i)
      ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
    (∫⁻L : PositiveLengths k2,w1 L s.2*∏i,ENNReal.ofReal (L.val i)
      ∂positiveLengthMeasure.restrict (physicalBox k2 W)))
  exact h.trans (Finset.sum_mul_sum Finset.univ Finset.univ
    (fun s : Fin k1=>∫⁻L : PositiveLengths k1,w0 L s*∏i,ENNReal.ofReal (L.val i)
      ∂positiveLengthMeasure.restrict (physicalBox k1 W))
    (fun s : Fin k2=>∫⁻L : PositiveLengths k2,w1 L s*∏i,ENNReal.ofReal (L.val i)
      ∂positiveLengthMeasure.restrict (physicalBox k2 W))).symm

theorem leading_integrals_le_product {k1 k2 : ℕ}
    (W : ℝ) (w0 : PositiveLengths k1→Fin k1→ℝ≥0∞)
    (w1 : PositiveLengths k2→Fin k2→ℝ≥0∞)
    (hw0 : ∀i,Measurable (fun L=>w0 L i)) (hw1 : ∀i,Measurable (fun L=>w1 L i)) :
    (∑x : LeadingIndex k1 k2,
      ∫⁻y : PositiveLengths (Fintype.card x.1.val.Edge),
        w0 (firstSourceLengths x.1.val y) (encode x).1 *
        w1 (secondSourceLengths x.1.val y) (encode x).2 * ∏e,ENNReal.ofReal (y.val e)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card x.1.val.Edge) W)) ≤
    (∑s : Fin k1,∫⁻L : PositiveLengths k1,w0 L s*∏i,ENNReal.ofReal (L.val i)
      ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
    (∑s : Fin k2,∫⁻L : PositiveLengths k2,w1 L s*∏i,ENNReal.ofReal (L.val i)
      ∂positiveLengthMeasure.restrict (physicalBox k2 W)) :=
  (leading_integrals_eq_product W w0 w1 hw0 hw1).le

/-- The original separately-clipped root ratios, actual candidate model,
both source factorials, ONE physical Jacobian and original positive box. -/
def actualCandidateIntegral (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {k1 k2 : ℕ} (x : LeadingIndex k1 k2)
    (d : Fin (Fintype.card (Vertex x.1.val)+1)→ℕ) (a0 a1 : ℕ)
    (lam W : ℝ) (J0 : PositiveLengths k1→ℝ) (J1 : PositiveLengths k2→ℝ) : ℝ≥0∞ :=
  ∫⁻y : PositiveLengths (Fintype.card x.1.val.Edge),
    ENNReal.ofReal (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
      ENNReal.ofReal (J0 (firstSourceLengths x.1.val y)/wpVolume G 0 (a0+k1)
        (carrierBoundaryLengths a0 (firstSourceLengths x.1.val y).val))*
      ENNReal.ofReal (J1 (secondSourceLengths x.1.val y)/wpVolume G 0 (a1+k2)
        (carrierBoundaryLengths a1 (secondSourceLengths x.1.val y).val))*
      ENNReal.ofReal (candidateGeometry P G x d lam y)*∏e,ENNReal.ofReal (y.val e)
      ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card x.1.val.Edge) W)

/-- Exact factorization of all original leading candidate integrals,
with the literal separately clipped root weights and physical Jacobian. -/
theorem actual_leading_candidate_integrals_eq
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {k1 k2 : ℕ}
    (d : (x : LeadingIndex k1 k2)→Fin (Fintype.card (Vertex x.1.val)+1)→ℕ)
    (a0 a1 : ℕ)
    (hd0 : ∀x,d x (WP.V5.Stage1.TwoRootSkeleton.selectedRoots x.1.val 0)=a0)
    (hd1 : ∀x,d x (WP.V5.Stage1.TwoRootSkeleton.selectedRoots x.1.val 1)=a1)
    (st0 : WP.Stable 0 (a0+k1)) (st1 : WP.Stable 0 (a1+k2))
    (lam : ℝ) (hlam : 0<lam) (W : ℝ)
    (J0 : PositiveLengths k1→ℝ) (J1 : PositiveLengths k2→ℝ)
    (hz0 : ∀L,wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 L.val)=0→J0 L=0)
    (hz1 : ∀L,wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 L.val)=0→J1 L=0)
    (hm0 : ∀i,Measurable (fun L=>ENNReal.ofReal (attachmentDensity P G lam a0 L i (J0 L))))
    (hm1 : ∀i,Measurable (fun L=>ENNReal.ofReal (attachmentDensity P G lam a1 L i (J1 L)))) :
    (∑x : LeadingIndex k1 k2,actualCandidateIntegral P G x (d x) a0 a1 lam W J0 J1) =
    (∑i : Fin k1,∫⁻L : PositiveLengths k1,
      ENNReal.ofReal (attachmentDensity P G lam a0 L i (J0 L))*∏s,ENNReal.ofReal (L.val s)
      ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
    (∑i : Fin k2,∫⁻L : PositiveLengths k2,
      ENNReal.ofReal (attachmentDensity P G lam a1 L i (J1 L))*∏s,ENNReal.ofReal (L.val s)
      ∂positiveLengthMeasure.restrict (physicalBox k2 W)) := by
  let w0 : PositiveLengths k1→Fin k1→ℝ≥0∞ := fun L i=>
    ENNReal.ofReal (attachmentDensity P G lam a0 L i (J0 L))
  let w1 : PositiveLengths k2→Fin k2→ℝ≥0∞ := fun L i=>
    ENNReal.ofReal (attachmentDensity P G lam a1 L i (J1 L))
  have he (x : LeadingIndex k1 k2) :
      actualCandidateIntegral P G x (d x) a0 a1 lam W J0 J1 =
      ∫⁻y : PositiveLengths (Fintype.card x.1.val.Edge),
        w0 (firstSourceLengths x.1.val y) (encode x).1 *
        w1 (secondSourceLengths x.1.val y) (encode x).2 * ∏e,ENNReal.ofReal (y.val e)
        ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card x.1.val.Edge) W) := by
    unfold actualCandidateIntegral
    apply lintegral_congr
    intro y
    rw [actual_candidate_nn_rebase x (d x) a0 a1 (hd0 x) (hd1 x) st0 st1 lam hlam y
      (J0 (firstSourceLengths x.1.val y)) (J1 (secondSourceLengths x.1.val y))
      (hz0 _) (hz1 _)]
  simp_rw [he]
  exact leading_integrals_eq_product W w0 w1 hm0 hm1

theorem actual_leading_candidate_integrals_le
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {k1 k2 : ℕ}
    (d : (x : LeadingIndex k1 k2)→Fin (Fintype.card (Vertex x.1.val)+1)→ℕ)
    (a0 a1 : ℕ)
    (hd0 : ∀x,d x (WP.V5.Stage1.TwoRootSkeleton.selectedRoots x.1.val 0)=a0)
    (hd1 : ∀x,d x (WP.V5.Stage1.TwoRootSkeleton.selectedRoots x.1.val 1)=a1)
    (st0 : WP.Stable 0 (a0+k1)) (st1 : WP.Stable 0 (a1+k2))
    (lam : ℝ) (hlam : 0<lam) (W : ℝ)
    (J0 : PositiveLengths k1→ℝ) (J1 : PositiveLengths k2→ℝ)
    (hz0 : ∀L,wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 L.val)=0→J0 L=0)
    (hz1 : ∀L,wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 L.val)=0→J1 L=0)
    (hm0 : ∀i,Measurable (fun L=>ENNReal.ofReal (attachmentDensity P G lam a0 L i (J0 L))))
    (hm1 : ∀i,Measurable (fun L=>ENNReal.ofReal (attachmentDensity P G lam a1 L i (J1 L)))) :
    (∑x : LeadingIndex k1 k2,actualCandidateIntegral P G x (d x) a0 a1 lam W J0 J1) ≤
    (∑i : Fin k1,∫⁻L : PositiveLengths k1,
      ENNReal.ofReal (attachmentDensity P G lam a0 L i (J0 L))*∏s,ENNReal.ofReal (L.val s)
      ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
    (∑i : Fin k2,∫⁻L : PositiveLengths k2,
      ENNReal.ofReal (attachmentDensity P G lam a1 L i (J1 L))*∏s,ENNReal.ofReal (L.val s)
      ∂positiveLengthMeasure.restrict (physicalBox k2 W)) :=
  (actual_leading_candidate_integrals_eq d a0 a1 hd0 hd1 st0 st1 lam hlam W J0 J1 hz0 hz1 hm0 hm1).le

end WP.V5.Stage1.TwoRootWeighted
