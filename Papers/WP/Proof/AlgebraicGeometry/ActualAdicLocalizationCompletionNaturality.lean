import Papers.WP.Proof.AlgebraicGeometry.ActualAdicLocalizationCompletion

/-! Passing from the original ideals to the original local rings preserves
and reflects the comparison of their genuine adic completions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Ideal R) (q : Ideal S) [p.IsMaximal] [q.IsMaximal] (h : p = q.comap f)

private abbrev Rₚ := Localization.AtPrime p
private abbrev Sₚ := Localization.AtPrime q
private abbrev g := Localization.localRingHom p q f h

omit [p.IsMaximal] [q.IsMaximal] in
private theorem completionIdeal_map_le (he : p = q.comap f) : p.map f ≤ q :=
  Ideal.map_le_iff_le_comap.mpr he.le

private instance : IsLocalHom (g f p q h) := Localization.isLocalHom_localRingHom p q f h

/-- The actual local-ring comparison of the original maximal completions. -/
abbrev actualLocalizedAdicComparison := adicCompletionMap_of_map_le (g f p q h)
  (maximalIdeal (Rₚ p)) (maximalIdeal (Sₚ q)) (map_maximalIdeal_le (g f p q h))

private abbrev i := actualAdicLocalizationCompletionIso p (Rₚ p)
private abbrev j := actualAdicLocalizationCompletionIso q (Sₚ q)
private abbrev F := adicCompletionMap_of_map_le f p q (completionIdeal_map_le f p q h)

set_option maxHeartbeats 2800000 in
-- Compare the consistent original maps on each representative of each original quotient.
/-- The original comparison and the actual maps into the local completions form a
commuting square. -/
theorem actualAdicLocalizationCompletion_natural (x : AdicCompletion p R) :
    actualLocalizedAdicComparison f p q h (i p x) = j q (F f p q h x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  let a := algebraMap R (Rₚ p)
  let b := algebraMap S (Sₚ q)
  have ha : p.map a ≤ maximalIdeal (Rₚ p) := (IsLocalization.AtPrime.map_eq_maximalIdeal p _).le
  have hb : q.map b ≤ maximalIdeal (Sₚ q) := (IsLocalization.AtPrime.map_eq_maximalIdeal q _).le
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ p n x)
  change evalₐ (maximalIdeal (Sₚ q)) n (adicCompletionMap_of_map_le (g f p q h)
    (maximalIdeal (Rₚ p)) (maximalIdeal (Sₚ q)) (map_maximalIdeal_le (g f p q h))
    (adicCompletionMap_of_map_le a p (maximalIdeal (Rₚ p)) ha x)) =
      evalₐ (maximalIdeal (Sₚ q)) n (adicCompletionMap_of_map_le b q (maximalIdeal (Sₚ q)) hb
        (F f p q h x))
  simp only [F, adicCompletionMap_of_map_le_eval]
  rw [← hr]
  simp only [Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (Localization.localRingHom_to_map p q f h r)

/-- The original comparison on completions is bijective exactly when its true local
comparison is. -/
theorem actualAdicLocalizationCompletion_bijective_iff :
    Function.Bijective (F f p q h) ↔
      Function.Bijective (actualLocalizedAdicComparison f p q h) := by
  have he : actualLocalizedAdicComparison f p q h ∘ i p = j q ∘ F f p q h :=
    funext (actualAdicLocalizationCompletion_natural f p q h)
  rw [← Function.Bijective.of_comp_iff' (j q).bijective, ← he]
  exact Function.Bijective.of_comp_iff _ (i p).bijective

end WP.AlgebraicGeometry
