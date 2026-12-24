import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStableBranchedCover

/-! Distinct local components separate in every integral cover with domain local rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

def TwoBranches (m : Ideal B) : Prop :=
  ∃ p q : Ideal B, p.IsPrime ∧ q.IsPrime ∧ p ≤ m ∧ q ≤ m ∧
    ∀ r : Ideal B, r.IsPrime → r ≤ p → r ≤ q → False

theorem TwoBranches.minimal {m p q : Ideal B} (hp : p ∈ minimalPrimes B)
    (hq : q ∈ minimalPrimes B) (hne : p ≠ q) (hp' : p ≤ m) (hq' : q ≤ m) :
    TwoBranches m := by
  refine ⟨p, q, hp.1.1, hq.1.1, hp', hq', fun r hr hrp hrq => hne ?_⟩
  exact (le_antisymm (hp.2 ⟨hr, bot_le⟩ hrp) hrp).trans
    (le_antisymm hrq (hq.2 ⟨hr, bot_le⟩ hrq))

theorem TwoBranches.going_down [Algebra A B] [Algebra.HasGoingDown A B]
    (m : Ideal B) [m.IsPrime] (h : TwoBranches (m.under A)) : TwoBranches m := by
  obtain ⟨p, q, hp, hq, hp', hq', hd⟩ := h
  obtain ⟨u, hu, hu', hu''⟩ := Ideal.exists_ideal_le_liesOver_of_le m hp'
  obtain ⟨v, hv, hv', hv''⟩ := Ideal.exists_ideal_le_liesOver_of_le m hq'
  refine ⟨u, v, hu', hv', hu, hv, ?_⟩
  intro r hr hr₁ hr₂
  apply hd (r.under A) inferInstance
  · rw [(Ideal.liesOver_iff _ _).mp hu'']
    exact Ideal.comap_mono hr₁
  · rw [(Ideal.liesOver_iff _ _).mp hv'']
    exact Ideal.comap_mono hr₂

theorem localization_kernel_le {p q : Ideal C} [p.IsPrime] [q.IsPrime] (h : p ≤ q) :
    RingHom.ker (algebraMap C (Localization.AtPrime q)) ≤ p := by
  intro x hx
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl
    (Localization.AtPrime q) x).mp hx
  exact (Ideal.IsPrime.mem_or_mem (I := p) inferInstance (hs.symm ▸ p.zero_mem)).resolve_left
    (fun h' => s.property (h h'))

theorem TwoBranches.separate [Algebra B C] [Algebra.IsIntegral B C]
    (hi : Function.Injective (algebraMap B C)) (m : Ideal B) [m.IsPrime]
    (h : TwoBranches m)
    (hC : ∀ P : Ideal C, ∀ _ : P.IsPrime, P.under B = m →
      IsDomain (Localization.AtPrime P)) :
    ∃ P Q : Ideal C, P.IsPrime ∧ Q.IsPrime ∧ P.under B = m ∧ Q.under B = m ∧ P ≠ Q := by
  have h₀ : (⊥ : Ideal C).under B = ⊥ := Ideal.comap_bot_of_injective _ hi
  obtain ⟨p, q, hp, hq, hp', hq', hd⟩ := h
  obtain ⟨u, _, hu, hu'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p
    (⊥ : Ideal C) (h₀.le.trans bot_le)
  obtain ⟨v, _, hv, hv'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q
    (⊥ : Ideal C) (h₀.le.trans bot_le)
  obtain ⟨P, hP, hP', heP⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral m u (hu'.le.trans hp')
  obtain ⟨Q, hQ, hQ', heQ⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral m v (hv'.le.trans hq')
  refine ⟨P, Q, hP', hQ', heP, heQ, ?_⟩
  rintro rfl
  let : IsDomain (Localization.AtPrime P) := hC P hP' heP
  let r := RingHom.ker (algebraMap C (Localization.AtPrime P))
  have : r.IsPrime := RingHom.ker_isPrime _
  apply hd (r.under B) inferInstance
  · rw [← hu']
    exact Ideal.comap_mono (localization_kernel_le hP)
  · rw [← hv']
    exact Ideal.comap_mono (localization_kernel_le hQ)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
