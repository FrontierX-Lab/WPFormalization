import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! Taking a positive power of a standard chart denominator preserves
the actual homogeneous localization and its corresponding ratios. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {G : ℕ → σ} [GradedRing G] {d : ℕ} {s : A} (hs : s ∈ G d)

private abbrev power_mem (k : ℕ) : s ^ (k + 1) ∈ G ((k + 1) • d) :=
  SetLike.pow_mem_graded _ hs

/-- The actual coordinate restriction from the denominator to a positive
power of the same homogeneous section. -/
def actualProjPowerChartRingMap (k : ℕ) : Away G s →+* Away G (s ^ (k + 1)) :=
  awayMap G (SetLike.pow_mem_graded k hs) (pow_succ' s k)

private theorem powerMap_apply (k n : ℕ) (x : A) (hx : x ∈ G (n • ((k + 1) • d))) :
    actualProjPowerChartRingMap hs k (Away.mk G hs (n * (k + 1)) x (by rwa [mul_smul])) =
      Away.mk G (power_mem hs k) n x hx := by
  apply HomogeneousLocalization.val_injective
  change (awayMap G (SetLike.pow_mem_graded k hs) (pow_succ' s k)
    (Away.mk G hs (n * (k + 1)) x (by rwa [mul_smul]))).val = _
  rw [awayMap_mk, Away.val_mk, Away.val_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, ← pow_mul]
  have he : s ^ (k * (n * (k + 1))) * s ^ ((k + 1) * n) =
      s ^ ((k + 1) * (n * (k + 1))) := by
    rw [← pow_add]
    congr 1
    ring
  rw [← he]
  ac_rfl

/-- Every chart fraction with a positive power as denominator can be
represented using the original section. -/
theorem actualProjPowerChartRingMap_surjective (k : ℕ) :
    Function.Surjective (actualProjPowerChartRingMap hs k) := by
  intro b
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective G (power_mem hs k) b
  exact ⟨_, powerMap_apply hs k n x hx⟩

/-- A common-degree ratio carries to the ratio with denominator the
positive power of the original chart section and the same numerator. -/
theorem actualProjPowerChartRingMap_ratio (k : ℕ) (a : A) (ha : a ∈ G ((k + 1) • d)) :
    actualProjPowerChartRingMap hs k (Away.mk G hs (k + 1) a ha) =
      Away.mk G (power_mem hs k) 1 a (by simpa only [one_smul] using ha) := by
  have hx : a ∈ G (1 • ((k + 1) • d)) := by simpa only [one_smul] using ha
  simpa only [one_mul] using powerMap_apply hs k 1 a hx

end WP.AlgebraicGeometry.MarkedCurves
