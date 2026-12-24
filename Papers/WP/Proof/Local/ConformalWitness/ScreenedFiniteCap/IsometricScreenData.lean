import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IsometricSideArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspCount

/-! Simplicity, original period, and the number of unoriented primitive
cusp classes are preserved by the same full deck action conjugacy. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.External.HyperbolicPacking

variable {Γ Δ : SurfaceGroup} {E : DeckIsometry} (h : IsometricDeckConjugacy Γ Δ E)

theorem simple_isometricDeckEquiv_iff (a : Deck Γ) (ha : IsAxial (a : PSL2)) :
    hasSimpleWaistTrace Δ (isometricDeckEquiv Γ Δ E h a : PSL2) ↔
      hasSimpleWaistTrace Γ (a : PSL2) := by
  obtain ⟨f, hf, P, hP, hTr⟩ := ha
  let e := isometricDeckEquiv Γ Δ E h
  let g := E ∘ f
  have hg : Isometry g := E.isometry.comp hf
  have hG (s : ℝ) : (e a : PSL2) • g s = g (s + P) := by
    change (e a : PSL2) • E (f s) = E (f (s + P))
    rw [← isometricDeckEquiv_action Γ Δ E h a (f s), hTr]
  rw [hasSimpleWaistTrace_iff_proj_injective Γ (a : PSL2) a.property f hf P hP hTr,
    hasSimpleWaistTrace_iff_proj_injective Δ (e a : PSL2) (e a).property g hg P hP hG]
  let Q := isometricQuotientHomeomorph h
  have hQ : projection Δ ∘ g = Q ∘ (projection Γ ∘ f) := rfl
  rw [hQ]
  exact ⟨fun hF s hs t ht he => hF hs ht (congrArg Q he), fun hF s hs t ht he =>
    hF hs ht (Q.injective he)⟩

theorem pslWaistLength_isometricDeckEquiv (a : Deck Γ) (ha : IsAxial (a : PSL2)) :
    pslWaistLength (isometricDeckEquiv Γ Δ E h a : PSL2) = pslWaistLength (a : PSL2) := by
  obtain ⟨f, hf, P, hP, hTr⟩ := ha
  let e := isometricDeckEquiv Γ Δ E h
  let g := E ∘ f
  have hg : Isometry g := E.isometry.comp hf
  have hG (s : ℝ) : (e a : PSL2) • g s = g (s + P) := by
    change (e a : PSL2) • E (f s) = E (f (s + P))
    rw [← isometricDeckEquiv_action Γ Δ E h a (f s), hTr]
  rw [pslWaistLength_eq_period (a : PSL2) f hf P hP hTr,
    pslWaistLength_eq_period (e a : PSL2) g hg P hP hG]

private theorem cuspConjugate_deck_algebraic (Γ : SurfaceGroup) (a b : Deck Γ) :
    cuspConjugate Γ (a : PSL2) (b : PSL2) ↔
      ∃ d : Deck Γ, b = d * a * d⁻¹ ∨ b = d * a⁻¹ * d⁻¹ := by
  constructor
  · rintro ⟨d, hd, he | he⟩
    · exact ⟨⟨d, hd⟩, Or.inl (Subtype.ext he)⟩
    · exact ⟨⟨d, hd⟩, Or.inr (Subtype.ext he)⟩
  · rintro ⟨d, he | he⟩
    · exact ⟨d.val, d.property, Or.inl (congrArg Subtype.val he)⟩
    · exact ⟨d.val, d.property, Or.inr (congrArg Subtype.val he)⟩

/-- Unoriented classes are preserved, including the inverse
identification. The same statement applies to waist classes. -/
theorem cuspConjugate_isometricDeckEquiv_iff (a b : Deck Γ) :
    cuspConjugate Δ (isometricDeckEquiv Γ Δ E h a : PSL2)
      (isometricDeckEquiv Γ Δ E h b : PSL2) ↔ cuspConjugate Γ (a : PSL2) (b : PSL2) := by
  let e := isometricDeckEquiv Γ Δ E h
  rw [cuspConjugate_deck_algebraic, cuspConjugate_deck_algebraic]
  change (∃ d : Deck Δ, e b = d * e a * d⁻¹ ∨ e b = d * (e a)⁻¹ * d⁻¹) ↔ _
  constructor
  · rintro ⟨d, he | he⟩
    · exact ⟨e.symm d, Or.inl (by
        simpa only [map_mul, map_inv, MulEquiv.symm_apply_apply] using congrArg e.symm he)⟩
    · exact ⟨e.symm d, Or.inr (by
        simpa only [map_mul, map_inv, MulEquiv.symm_apply_apply] using congrArg e.symm he)⟩
  · rintro ⟨d, he | he⟩
    · exact ⟨e d, Or.inl (by simpa only [map_mul, map_inv] using congrArg e he)⟩
    · exact ⟨e d, Or.inr (by simpa only [map_mul, map_inv] using congrArg e he)⟩

private theorem primitiveParabolic_isometricDeckEquiv_iff (a : Deck Γ) :
    (IsPrimitiveIn Δ.val.group (isometricDeckEquiv Γ Δ E h a : PSL2) ∧
      IsParabolicPSL (isometricDeckEquiv Γ Δ E h a : PSL2)) ↔
      (IsPrimitiveIn Γ.val.group (a : PSL2) ∧ IsParabolicPSL (a : PSL2)) := by
  let b := isometricDeckEquiv Γ Δ E h a
  have hp := primitive_isometricDeckEquiv_iff h a
  have hA := not_congr (axial_isometricDeckEquiv_iff h a)
  constructor
  · rintro ⟨hb, hpB⟩
    have ha := hp.mp hb
    exact ⟨ha, (parabolic_iff_not_axial_of_deck Γ a ha.1 ha.2.1).mpr
      (hA.mp ((parabolic_iff_not_axial_of_deck Δ b hb.1 hb.2.1).mp hpB))⟩
  · rintro ⟨ha, hpA⟩
    have hb := hp.mpr ha
    exact ⟨hb, (parabolic_iff_not_axial_of_deck Δ b hb.1 hb.2.1).mpr
      (hA.mpr ((parabolic_iff_not_axial_of_deck Γ a ha.1 ha.2.1).mp hpA))⟩

include h in
/-- The exact physical cusp-count test is invariant under full pointed
conjugacy, with arbitrary cusp labels forgotten. -/
theorem hasAtLeastCuspClasses_isometricDeckConjugacy_iff (k : ℕ) :
    hasAtLeastCuspClasses Δ k ↔ hasAtLeastCuspClasses Γ k := by
  let e := isometricDeckEquiv Γ Δ E h
  constructor
  · rintro ⟨b, hb, hDistinct⟩
    let B (i : Fin k) : Deck Δ := ⟨b i, (hb i).1.1⟩
    let A (i : Fin k) := e.symm (B i)
    have hAB (i : Fin k) : e (A i) = B i := e.apply_symm_apply (B i)
    refine ⟨fun i => (A i : PSL2), fun i => ?_, fun i j hij hab => ?_⟩
    · apply (primitiveParabolic_isometricDeckEquiv_iff h (A i)).mp
      change IsPrimitiveIn Δ.val.group (e (A i) : PSL2) ∧ IsParabolicPSL (e (A i) : PSL2)
      rw [hAB]
      exact hb i
    · apply hDistinct hij
      have he := (cuspConjugate_isometricDeckEquiv_iff h (A i) (A j)).mpr hab
      change cuspConjugate Δ (e (A i) : PSL2) (e (A j) : PSL2) at he
      rw [hAB, hAB] at he
      exact he
  · rintro ⟨a, ha, hDistinct⟩
    let A (i : Fin k) : Deck Γ := ⟨a i, (ha i).1.1⟩
    exact ⟨fun i => (e (A i) : PSL2),
      fun i => (primitiveParabolic_isometricDeckEquiv_iff h (A i)).mpr (ha i),
      fun i j hij hB => hDistinct hij ((cuspConjugate_isometricDeckEquiv_iff h (A i) (A j)).mp hB)⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
