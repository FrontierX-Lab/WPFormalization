import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenHyperbolicClass
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.HyperbolicClassIndex

/-! The full nonnegative original hyperbolic Green trace, with the
genuine oriented primitive labels and all positive repetitions. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.Uniqueness
open WP.Geometry.ActualOrientedPrimitive WP.V5.Spectral.ActualTraceDeterministic

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private abbrev Repetitions := Primitive Γ × ℕ

private def hyperbolicRepetitionClass (p : Repetitions Γ) : Set Γ :=
  { a | ∃ g : Γ, a = g * (deckElement Γ p.1) ^ (p.2 + 1) * g⁻¹ }

private def hyperbolicDeck : Set Γ :=
  { a | 2 < |Matrix.trace (a : SL(2,ℝ)).val| }

private theorem hyperbolicRepetitionClass_subset (p : Repetitions Γ) :
    hyperbolicRepetitionClass Γ p ⊆ hyperbolicDeck Γ := by
  rintro a ⟨g,rfl⟩
  change 2 < |Matrix.trace ((g * (deckElement Γ p.1) ^ (p.2+1) * g⁻¹ : Γ) :
    SL(2,ℝ)).val|
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,trace_conjugate]
  exact source_oriented_positive_power_hyperbolic Γ p.1 p.2

private def hyperbolicDeckPartition :
    (Σ p : Repetitions Γ, hyperbolicRepetitionClass Γ p) ≃ hyperbolicDeck Γ :=
  Equiv.ofBijective (fun p => ⟨p.2.val,hyperbolicRepetitionClass_subset Γ p.1 p.2.property⟩) (by
    constructor
    · rintro ⟨p,a⟩ ⟨q,b⟩ hab
      have hVal : a.val = b.val := congrArg Subtype.val hab
      obtain ⟨key,_,hUnique⟩ := source_hyperbolic_conjugacy_key Γ a.val
        (hyperbolicRepetitionClass_subset Γ p a.property)
      have hp : p = key := hUnique p a.property
      have hq : q = key := hUnique q (by rw [hVal]; exact b.property)
      have hpq := hp.trans hq.symm
      cases hpq
      have hab' : a = b := Subtype.ext hVal
      cases hab'
      rfl
    · intro a
      obtain ⟨p,hp,_⟩ := source_hyperbolic_conjugacy_key Γ a.val a.property
      exact ⟨⟨p,⟨a.val,hp⟩⟩,Subtype.ext rfl⟩)

private theorem hyperbolic_repetitions_countable : Countable (Repetitions Γ) := by
  let f (p : Repetitions Γ) : hyperbolicDeck Γ :=
    ⟨(deckElement Γ p.1)^(p.2+1),source_oriented_positive_power_hyperbolic Γ p.1 p.2⟩
  apply Function.Injective.countable (f := f)
  intro p q h
  have hEq : (f p).val = (f q).val := congrArg Subtype.val h
  obtain ⟨key,_,hUnique⟩ := source_hyperbolic_conjugacy_key Γ (f p).val (f p).property
  have hp : (f p).val ∈ hyperbolicRepetitionClass Γ p := ⟨1,by simp [f]⟩
  have hq : (f p).val ∈ hyperbolicRepetitionClass Γ q := by rw [hEq]; exact ⟨1,by simp [f]⟩
  exact (hUnique p hp).trans (hUnique q hq).symm

/-- The genuine full hyperbolic deck Green contribution is exactly the
actual oriented positive-repetition series on the real initial line. -/
theorem actual_hyperbolic_green_trace_lintegral (s : ℝ) (hs : 1 < s) :
    let K (r : ℝ) := ENNReal.ofReal (freeHyperbolicGreenProfile (s : ℂ) r).re
    (∫⁻ z in OrbitSurface.fundamentalDomain Γ,
      ∑' a : hyperbolicDeck Γ, K (dist z (a.val • z))) =
      ∑' p : Repetitions Γ,
        let L := length Γ p.1
        let v := ((p.2 + 1 : ℕ) : ℝ) * L
        ENNReal.ofReal (L * Real.exp (-(s-1/2)*v) / ((2*s-1) * (2 * Real.sinh (v/2)))) := by
  dsimp only
  letI : Countable (Repetitions Γ) := hyperbolic_repetitions_countable Γ
  let K (r : ℝ) := ENNReal.ofReal (freeHyperbolicGreenProfile (s : ℂ) r).re
  let J (p : Repetitions Γ) (z : ℍ) :=
    ∑' a : hyperbolicRepetitionClass Γ p, K (dist z (a.val • z))
  let D := OrbitSurface.fundamentalDomain Γ
  let μ := (volume : Measure ℍ).restrict D
  have hK : Measurable K := ENNReal.measurable_ofReal.comp
    (Complex.continuous_re.measurable.comp (free_hyperbolic_green_profile_measurable s hs))
  have hJ (p : Repetitions Γ) : Measurable (J p) :=
    Measurable.tsum (fun a : hyperbolicRepetitionClass Γ p => hK.comp
      (continuous_id.dist (continuous_const_smul (a.val : SL(2,ℝ)))).measurable)
  have hPoint (z : ℍ) : (∑' a : hyperbolicDeck Γ, K (dist z (a.val • z))) = ∑' p, J p z := by
    rw [← (hyperbolicDeckPartition Γ).tsum_eq]
    exact ENNReal.tsum_sigma (fun p (a : hyperbolicRepetitionClass Γ p) =>
      K (dist z (a.val • z)))
  change (∫⁻ z, (∑' a : hyperbolicDeck Γ, K (dist z (a.val • z))) ∂μ) = _
  simp_rw [hPoint]
  rw [lintegral_tsum (fun p => (hJ p).aemeasurable)]
  apply tsum_congr
  intro p
  have h := actual_green_hyperbolic_class_lintegral Γ s hs (deckElement Γ p.1)
    (source_orientedDeck_hyperbolic Γ p.1) (source_orientedDeck_primitive Γ p.1)
      (p.2+1) (Nat.succ_pos p.2)
  change (∫⁻ z in D, J p z) = _
  dsimp only at h
  rw [source_orientedDeck_length Γ p.1] at h
  exact h

end WP.V5.Spectral.SchulzeExact
