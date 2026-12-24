import Papers.WP.Proof.Local.SourceAttachmentPrinted.Integral

/-! Honest monotone NN enlargement: the shared physical box and finite
pair cap may be enlarged after the true independent-coordinate split.
No support, finiteness, or desired mean is assumed. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.AttachmentPrinted
open WP.External WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootWeighted WP.V5.Spectral
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

theorem actual_attachment_box_le_global (a k : ℕ) (st : WP.Stable 0 (a+k))
    (lam W R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
    (∑i : Fin k,∫⁻L : PositiveLengths k,
      ENNReal.ofReal (attachmentDensity P G lam a L i
        (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)))*
        ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure.restrict (physicalBox k W))≤
    (∑i : Fin k,∫⁻L : PositiveLengths k,
      ENNReal.ofReal (attachmentDensity P G lam a L i
        (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)))*
        ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure):=by
  apply Finset.sum_le_sum
  intro i _hi
  exact setLIntegral_le_lintegral _ _

/-- Finite common type boxes enlarge to the original complete ordered
nonnegative type sum without any box-cardinality multiplicity. -/
theorem finite_type_box_le_all (M : ℕ) (V : ℕ→ℕ→ℝ≥0∞) :
    (∑k∈Finset.range (M+3),∑a∈Finset.range (M+3),V k a)≤∑'k,∑'a,V k a:=by
  calc
    _≤∑k∈Finset.range (M+3),∑'a,V k a:=
      Finset.sum_le_sum (fun k _=>ENNReal.sum_le_tsum _)
    _≤_:=ENNReal.sum_le_tsum _

/-- Actual finite inherited cusp/root types, all normal stable conditions
and original slot factors, enlarged to the genuine all-positive-length
source attachment expression. No claimed finiteness by default. -/
theorem actual_finite_attachments_le_global_types (M : ℕ)
    (lam W R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
    (∑k∈Finset.range (M+3),∑a∈Finset.range (M+3),
      if st : WP.Stable 0 (a+k) then
        ∑i : Fin k,∫⁻L : PositiveLengths k,
          ENNReal.ofReal (attachmentDensity P G lam a L i
            (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)))*
            ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure.restrict (physicalBox k W)
      else 0)≤
    ∑'k,∑'a,if st : WP.Stable 0 (a+k) then
      ∑i : Fin k,∫⁻L : PositiveLengths k,
        ENNReal.ofReal (attachmentDensity P G lam a L i
          (sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f)))*
          ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure
      else 0:=by
  apply (finite_type_box_le_all M _).trans
  apply ENNReal.tsum_le_tsum
  intro k
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases st : WP.Stable 0 (a+k)
  · simp only [dite_eq_left st]
    exact actual_attachment_box_le_global F a k st lam W R hR j hj f
  · simp only [dite_eq_right st,le_refl]

end WP.V5.Stage1.AttachmentPrinted
