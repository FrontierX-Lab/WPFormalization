import Papers.WP.Proof.AlgebraicGeometry.ActualPowerChartOverlap
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-! Replace each denominator by a power in a common degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open HomogeneousLocalization MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {G : ℕ → Submodule R A} [GradedAlgebra G] {d : ℕ} {s : A}

local instance standardDenominatorAlgebra (G : ℕ → Submodule R A) [GradedAlgebra G] (s : A) :
    Algebra R (Away G s) :=
  ((fromZeroRingHom G _).comp (algebraMap R (G 0))).toAlgebra

private def changeDen (hs : s ∈ G d) (k : ℕ) : Away G s →ₐ[R] Away G (s ^ (k + 1)) where
  __ := awayMap G (SetLike.pow_mem_graded k hs) (pow_succ' s k)
  commutes' _ := awayMap_fromZeroRingHom ..

private theorem changeDen_apply (hs : s ∈ G d) (k n : ℕ)
    (x : A) (hx : x ∈ G (n • ((k + 1) • d))) :
    changeDen hs k (Away.mk G hs (n * (k + 1)) x (by rwa [mul_smul])) =
      Away.mk G (SetLike.pow_mem_graded (k + 1) hs) n x hx := by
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

/-- The ratio chart continues to be generated after normalizing its
denominator to lie in the common degree of all numerators. -/
theorem actualPowerRatio_surjective_of_power (hs : s ∈ G d) (k : ℕ)
    (hgen : Function.Surjective (aeval (R := R) (fun x : G ((k + 1) • d) =>
      Away.mk G hs (k + 1) x.val x.property))) :
    Function.Surjective
      (aeval (R := R) (actualPowerRatio (SetLike.pow_mem_graded (k + 1) hs))) := by
  let c := changeDen hs k
  have he (x : G ((k + 1) • d)) : c (Away.mk G hs (k + 1) x.val x.property) =
      actualPowerRatio (SetLike.pow_mem_graded (k + 1) hs) x := by
    have hx : x.val ∈ G (1 • ((k + 1) • d)) := by rw [one_smul]; exact x.property
    simpa only [one_mul, actualPowerRatio] using changeDen_apply hs k 1 x.val hx
  intro z
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective G (SetLike.pow_mem_graded (k + 1) hs) z
  rw [← changeDen_apply hs k n x hx]
  obtain ⟨p, hp⟩ := hgen (Away.mk G hs (n * (k + 1)) x (by rwa [mul_smul]))
  refine ⟨p, ?_⟩
  have h := congrArg c hp
  rw [comp_aeval_apply, funext he] at h
  exact h

/-- Surjectivity of polynomial evaluation gives the ring-map criterion
used for comparison on overlaps, for arbitrary target rings. -/
theorem actualPowerRatioGenerates_of_surjective (hs : s ∈ G d)
    (h : Function.Surjective (aeval (R := R) (actualPowerRatio hs))) :
    actualPowerRatioGenerates hs := by
  intro T _ f g h₀ he
  let p := (aeval (R := R) (actualPowerRatio hs)).toRingHom
  have e : f.comp p = g.comp p := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [p, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      exact DFunLike.congr_fun h₀ r
    · intro x
      simp only [p, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]
      exact he x
  apply RingHom.ext
  intro a
  obtain ⟨b, rfl⟩ := h a
  exact DFunLike.congr_fun e b

end WP.AlgebraicGeometry.MarkedCurves
