import Papers.WP.Proof.Local.GenuineCutModuli.Objects
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.BoundedCarrierCount
open Set MeasureTheory WP.V5.GenuineChildCut
open scoped ENNReal

/-- The actual positive edge-length comap measure in the WP cutting law is
the ORIGINAL Lebesgue measure on the strict positive box, with no additional
Jacobian or probability normalization. Valid also in dimension zero. -/
theorem positive_length_box_lintegral_eq (r : ℕ) (W : ℝ) (F : (Fin r → ℝ) → ℝ≥0∞) :
    (∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W}, F x.val ∂positiveLengthMeasure) =
      ∫⁻t in {t : Fin r → ℝ | ∀e, 0<t e ∧ t e≤W}, F t := by
  have hs : MeasurableSet {t : Fin r → ℝ | ∀e, 0<t e} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter
      (fun e : Fin r => measurableSet_lt measurable_const (measurable_pi_apply e))
  change (∫⁻x : {t : Fin r → ℝ // ∀e, 0<t e} in {x | ∀e,x.val e≤W},
    F x.val ∂(volume : Measure (Fin r → ℝ)).comap Subtype.val) = _
  refine (setLIntegral_subtype (μ := (volume : Measure (Fin r → ℝ))) hs
    {x : {t : Fin r → ℝ // ∀e, 0<t e} | ∀e,x.val e≤W} F).trans ?_
  have heSet : (Subtype.val : {t : Fin r → ℝ // ∀e,0<t e} → (Fin r → ℝ)) ''
      {x | ∀e,x.val e≤W}={t : Fin r → ℝ | ∀e,0<t e ∧ t e≤W} := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact fun e => ⟨x.property e,hx e⟩
    · intro ht
      exact ⟨⟨t,fun e => (ht e).1⟩,fun e => (ht e).2,rfl⟩
  exact congrArg (fun S : Set (Fin r → ℝ) => ∫⁻t in S, F t) heSet

/-- The literal positive WP length integral is dominated by the full closed
box used in the genuine c=1 coefficient estimate. No integrand measurability
or new source result assumption is required for this monotone bound. -/
theorem positive_length_box_lintegral_le_closed (r : ℕ) (W : ℝ) (F : (Fin r → ℝ) → ℝ≥0∞) :
    (∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W}, F x.val ∂positiveLengthMeasure) ≤
      ∫⁻t in Icc (0 : Fin r → ℝ) (fun _ => W), F t := by
  rw [positive_length_box_lintegral_eq]
  apply lintegral_mono_set
  intro t ht
  exact ⟨fun e => (ht e).1.le,fun e => (ht e).2⟩

end WP.V5.Stage1.BoundedCarrierCount
