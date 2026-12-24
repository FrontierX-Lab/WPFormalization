import Papers.WP.Proof.Local.SupportFibreConjugacy.RawValue
import Papers.WP.Proof.Local.FrameConjugacy.Measure

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Local.SupportFibreConjugacy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.JointSupport WP.V5.Local.WordLines WP.V5.Local.Factorial
open WP.V5.Local.FrameConjugacy

theorem deck_conjugates_self (Gamma : SurfaceGroup) (a : Deck Gamma) :
    Gamma.val.group.map (MulAut.conj (a : PSL2)).toMonoidHom=Gamma.val.group := by
  ext b
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact Gamma.val.group.mul_mem (Gamma.val.group.mul_mem a.property hc)
      (Gamma.val.group.inv_mem a.property)
  · intro hb
    refine ⟨(a : PSL2)⁻¹*b*(a : PSL2),
      Gamma.val.group.mul_mem (Gamma.val.group.mul_mem (Gamma.val.group.inv_mem a.property) hb) a.property,?_⟩
    change (a : PSL2)*((a : PSL2)⁻¹*b*(a : PSL2))*(a : PSL2)⁻¹=b
    group

/-- Actual tuple-only support factorial observable on the oriented frame
quotient. Its representative independence is now proved. -/
def quotientRawTupleValue (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) : FrameBundle Gamma.val → ℝ≥0∞ :=
  Quotient.lift (rawTupleValue Gamma.val R j f) (by
    intro h k hhk
    obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp hhk
    exact rawTupleValue_conjugacy Gamma.val Gamma.val (a : PSL2)
      (deck_conjugates_self Gamma.val a) R j f k)

@[simp] theorem quotientRawTupleValue_projection (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (h : PSL2) :
    quotientRawTupleValue Gamma R j f (frameProjection Gamma.val h)=rawTupleValue Gamma.val R j f h := rfl

/-- Generic actual frame-quotient Borel descent; the function is held as a
parameter so no geometric integral is unfolded by quotient reduction. -/
theorem measurable_frameQuotient_lift (Gamma : SurfaceGroup) (F : PSL2 → ℝ≥0∞)
    (hInv : ∀ a b, (MulAction.orbitRel (Deck Gamma) PSL2).r a b → F a=F b)
    (hF : @Measurable PSL2 ℝ≥0∞ (borel PSL2) inferInstance F) :
    @Measurable (FrameBundle Gamma) ℝ≥0∞ (borel (FrameBundle Gamma)) inferInstance
      (Quotient.lift F hInv : FrameBundle Gamma → ℝ≥0∞) := by
  let := FixedTuple.frameBundle_t2 Gamma
  let := FixedTuple.frameBundle_secondCountable Gamma
  exact (Measurable.measurable_comp_iff_of_surjective
    (f := frameProjection Gamma) (g := Quotient.lift F hInv)
    (continuous_frameProjection Gamma).measurable
    (show Surjective (frameProjection Gamma) from Quotient.mk_surjective)).mp hF

theorem measurable_quotientRawTupleValue (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    @Measurable (FrameBundle Gamma.val) ℝ≥0∞ (borel (FrameBundle Gamma.val)) inferInstance
      (quotientRawTupleValue Gamma R j f) := by
  have hm : @Measurable PSL2 ℝ≥0∞ (borel PSL2) inferInstance
      (fun h : PSL2 => rawTupleValue Gamma.val R j f h) :=
    Measurable.of_uncurry_left (f := fun G : CoreGroup => fun h : PSL2 => rawTupleValue G.val R j f h)
      (measurable_rawTupleValue R j f hf) (x := Gamma)
  exact measurable_frameQuotient_lift Gamma.val (fun h : PSL2 => rawTupleValue Gamma.val R j f h) _ hm

/-- Exact naturality under the ACTUAL oriented frame quotient map. -/
theorem quotientRawTupleValue_conjugacy (Gamma Delta : CoreGroup) (C : PSL2)
    (hC : Gamma.val.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.val.group)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (fr : FrameBundle Gamma.val) :
    quotientRawTupleValue Delta R j f (frameMap Gamma.val Delta.val C hC fr)=
      quotientRawTupleValue Gamma R j f fr := by
  refine Quotient.inductionOn fr ?_
  intro h
  exact rawTupleValue_conjugacy Gamma.val Delta.val C hC R j f h

/-- Same original coordinate fibre and actual unnormalized frame quotient
integral. No coordinate-dependent test is asserted to descend. -/
theorem supportCoordinateFibre_eq_quotientRawTupleValue (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    supportCoordinateFibre R j (fun p => f p.2) Gamma=
      ∫⁻ fr, quotientRawTupleValue Gamma R j f fr ∂frameMeasure Gamma.val := by
  rw [supportCoordinateFibre_eq_frameCoordinates,frameMeasure,lintegral_map]
  · apply lintegral_congr
    intro p
    exact (rawTupleValue_modelFrame Gamma R j f p).symm
  · exact measurable_quotientRawTupleValue Gamma R j f hf
  · exact (continuous_frameProjection Gamma.val).measurable.comp continuous_modelFrame.measurable

/-- FULL fibre invariance under ONE actual PSL conjugator, for every order
including zero and every nonnegative Borel tuple test. Infinite total
complete-cover area is retained. No measure equality or statistic is a premise. -/
theorem supportCoordinateFibre_conjugacy (Gamma Delta : CoreGroup) (C : PSL2)
    (hC : Gamma.val.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.val.group)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    supportCoordinateFibre R j (fun p => f p.2) Gamma=
      supportCoordinateFibre R j (fun p => f p.2) Delta := by
  rw [supportCoordinateFibre_eq_quotientRawTupleValue Gamma R j f hf,
    supportCoordinateFibre_eq_quotientRawTupleValue Delta R j f hf]
  have hmp := actual_frameMap_measurePreserving Gamma.val Delta.val C hC
  rw [←hmp.lintegral_comp (measurable_quotientRawTupleValue Delta R j f hf)]
  apply lintegral_congr
  intro fr
  exact (quotientRawTupleValue_conjugacy Gamma Delta C hC R j f fr).symm

end WP.V5.Local.SupportFibreConjugacy
