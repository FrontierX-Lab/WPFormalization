import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! The invariant principal open where a finite orbit is separated by one coordinate. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.NefFoundations

variable {B G : Type} [CommRing B] [Group G] [Fintype G] [MulSemiringAction G B]

private def orbitSeparatorFactor (x : B) (pair : G × G) : B := by
  classical
  exact if pair.1 = pair.2 then 1 else pair.1 • x - pair.2 • x

/-- The ordered orbit differences have an invariant product, including all nontrivial pairs. -/
def orbitSeparatingDiscriminant (x : B) : B := ∏ pair : G × G, orbitSeparatorFactor x pair

/-- Left translation permutes the ordered pairs in the separating discriminant. -/
theorem smul_orbitSeparatingDiscriminant (g : G) (x : B) :
    g • orbitSeparatingDiscriminant (G := G) x = orbitSeparatingDiscriminant (G := G) x := by
  classical
  let perm := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.mulLeft g)
  have permFactor (pair : G × G) :
      g • orbitSeparatorFactor x pair = orbitSeparatorFactor x (perm pair) := by
    have he : (perm pair).1 = (perm pair).2 ↔ pair.1 = pair.2 :=
      (Equiv.mulLeft g).injective.eq_iff
    by_cases h : pair.1 = pair.2
    · simp only [orbitSeparatorFactor, h, he.mpr h, ite_true, smul_one]
    · simp only [orbitSeparatorFactor, h, mt he.mp h, ite_false, smul_sub, ← mul_smul]
      rfl
  change (MulSemiringAction.toRingHom G B g) (∏ pair : G × G, orbitSeparatorFactor x pair) = _
  rw [map_prod]
  change (∏ pair : G × G, g • orbitSeparatorFactor x pair) = _
  simp only [permFactor]
  exact perm.prod_comp (orbitSeparatorFactor x)

/-- A point with separated translates lies in the original discriminant open. -/
theorem orbitSeparatingDiscriminant_eval_ne_zero {K : Type} [Field K] (e : B →+* K) (x : B)
    (hSeparates : ∀ ⦃g h : G⦄, g ≠ h → e (g • x) ≠ e (h • x)) :
    e (orbitSeparatingDiscriminant (G := G) x) ≠ 0 := by
  classical
  rw [orbitSeparatingDiscriminant, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun pair _ => ?_
  by_cases h : pair.1 = pair.2
  · simp [orbitSeparatorFactor, h]
  · simpa only [orbitSeparatorFactor, h, ite_false, map_sub, sub_ne_zero] using hSeparates h

/-- The discriminant descends to the invariant algebra and inverting it separates each orbit. -/
theorem exists_invariant_orbitDiscriminant_away_unit {A : Type} [CommRing A] [Algebra A B]
    [Algebra.IsInvariant A B G] (x : B) :
    ∃ d : A, algebraMap A B d = orbitSeparatingDiscriminant (G := G) x ∧
      ∀ ⦃g h : G⦄, g ≠ h →
        IsUnit (algebraMap B (Localization.Away (algebraMap A B d)) (g • x - h • x)) := by
  classical
  obtain ⟨d, hD⟩ := Algebra.IsInvariant.isInvariant (A := A)
    (orbitSeparatingDiscriminant (G := G) x) (fun g => smul_orbitSeparatingDiscriminant g x)
  refine ⟨d, hD, ?_⟩
  intro g h hne
  have hFactor : g • x - h • x ∣ algebraMap A B d := by
    rw [hD, orbitSeparatingDiscriminant]
    have hMem := Finset.dvd_prod_of_mem (orbitSeparatorFactor x) (Finset.mem_univ (g, h))
    simpa only [orbitSeparatorFactor, hne, ite_false] using hMem
  exact isUnit_of_dvd_unit (map_dvd _ hFactor) (IsLocalization.Away.algebraMap_isUnit _)

end WP.NefFoundations
