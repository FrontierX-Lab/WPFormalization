import Papers.WP.Proof.Spectral.Huang.FirstMoment.J9
import Papers.WP.Proof.Spectral.Huang.Critical.ActualSharpEnvelopeMoment

/-! Exact comparison with the registered theorem. Only the independent
polynomial-transfer witness remains outside the actual common source. -/

noncomputable section

set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.SharpFirstMoment.Paper
open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
    (b : HuangBump)

/-- At the same cutoff the two targets agree by definition, including all quantifiers. -/
theorem target_iff (d : HuangPolynomialData G H A b) (I J bf : ℝ) :
    PaperFirstMoment G H A b d.length I J bf ↔ FirstMomentTarget G H A b d I J bf :=
  Iff.rfl

theorem all_data (d : HuangPolynomialData G H A b) :
    ∃ I J bf : ℝ, FirstMomentTarget G H A b d I J bf := by
  obtain ⟨I, J, bf, h⟩ := uniform_first_moment.{u, v, w} b
    ⟨d.length, d.bound, d.length_ge_one, d.bound_nonneg, d.multiplier_gt_one, d.convolution_tests⟩
  exact ⟨I, J, bf, (target_iff G H A b d I J bf).mp (h G H A)⟩

theorem exact_source_iff :
    (∃ (d : HuangPolynomialData G H A b) (I J bf : ℝ), FirstMomentTarget G H A b d I J bf) ↔
      Nonempty (HuangPolynomialData G H A b) := by
  constructor
  · rintro ⟨d, _⟩
    exact ⟨d⟩
  · rintro ⟨d⟩
    exact ⟨d, all_data G H A b d⟩

/-- The canonical expectations depend on G and H. No realization at any individual
bordered fibre is involved in this transport. -/
def transport (A' : HuangCarrierGeometry G H) (d : HuangPolynomialData G H A' b) :
    HuangPolynomialData G H A b :=
  ⟨d.length, d.bound, d.coefficientBase, d.degreeExponent, d.length_ge_one, d.bound_nonneg,
    d.multiplier_gt_one, d.convolution_tests, d.coefficientBase_pos, d.degreeExponent_pos,
    d.transfer⟩

theorem carrier_iff (A' : HuangCarrierGeometry G H) :
    (∃ (d : HuangPolynomialData G H A b) (I J bf : ℝ), FirstMomentTarget G H A b d I J bf) ↔
      (∃ (d : HuangPolynomialData G H A' b) (I J bf : ℝ), FirstMomentTarget G H A' b d I J bf) := by
  rw [exact_source_iff, exact_source_iff]
  exact ⟨Nonempty.map (transport G H A' b A), Nonempty.map (transport G H A b A')⟩

/-- The critical-envelope theorem has an unconditional finite-parameter conjunct
before its additional eventual statement. A single physical realization on the same
G and H suffices even if the given carrier has different bordered fibres. -/
theorem unresolved_part_iff :
    (∃ (d : HuangPolynomialData G H A b) (I J bf : ℝ), FirstMomentTarget G H A b d I J bf) ↔
      (¬∃ (A' : HuangCarrierGeometry G H) (B : SourceBundle A'.ambient A'.complete_domain)
        (W : ClassicalWPSource B), Nonempty (ClassicalBorderedWPSource W A'.bordered)) →
          Nonempty (HuangPolynomialData G H A b) := by
  rw [exact_source_iff]
  constructor
  · exact fun h _ => h
  · intro hn
    by_cases h : ∃ (A' : HuangCarrierGeometry G H)
        (B : SourceBundle A'.ambient A'.complete_domain) (W : ClassicalWPSource B),
        Nonempty (ClassicalBorderedWPSource W A'.bordered)
    · obtain ⟨A', B, W, ⟨D⟩⟩ := h
      obtain ⟨d, I, J, bf, hfull, _⟩ :=
        CriticalMeanProof.actual_critical_envelope_sharp_first_moment G H A' B W D b
      exact (exact_source_iff G H A b).mp
        ((carrier_iff G H A b A').mpr ⟨d, I, J, bf, hfull⟩)
    · exact hn h

end WP.V5.Spectral.SharpFirstMoment.Paper
