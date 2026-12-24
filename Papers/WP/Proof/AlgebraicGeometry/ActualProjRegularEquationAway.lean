import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Localization.Away.Basic

/-! The original section gives a regular degree-zero fraction on each
chart provided by a homogeneous denominator of the same degree. -/

noncomputable section
set_option autoImplicit false

open HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {A B σ τ : Type*} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The exact degree-zero section equation (f/g) in the chart ring of
the original projective scheme. -/
def actualProjDegreeZeroEquation {f g : A} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d) : Away 𝒜 g :=
  Away.mk 𝒜 hg 1 f (by simpa only [one_nsmul] using hf)

/-- The equation is covariant for the chart map of the same graded ring
homomorphism, with the original numerator and denominator. -/
theorem actualProjDegreeZeroEquation_map (q : 𝒜 →+*ᵍ ℬ) {f g : A} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d) :
    Away.map q g (actualProjDegreeZeroEquation hf hg) =
      actualProjDegreeZeroEquation (q.2 hf) (q.2 hg) :=
  Away.map_mk q g hg 1 f (by simpa only [one_nsmul] using hf)

/-- Regularity of the true homogeneous numerator implies regularity of
its degree-zero equation, even if the chart denominator is a zero divisor. -/
theorem actualProjDegreeZeroEquation_isRegular {f g : A} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d) (hRegular : IsRegular f) :
    IsRegular (actualProjDegreeZeroEquation hf hg) := by
  let t := actualProjDegreeZeroEquation hf hg
  have hCancel (a : Away 𝒜 g) (ha : t * a = 0) : a = 0 := by
    obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective 𝒜 hg a
    have hVal := congrArg (fun z : Away 𝒜 g => z.val) ha
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_zero] at hVal
    simp only [t, actualProjDegreeZeroEquation, Away.val_mk] at hVal
    rw [Localization.mk_mul, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hVal
    obtain ⟨m, hm⟩ := hVal
    have hm' : f * ((m : A) * b) = 0 :=
      (mul_left_comm f (m : A) b).trans hm
    have hZero : (m : A) * b = 0 :=
      (isLeftRegular_iff_right_eq_zero_of_mul.mp hRegular.left) _ hm'
    apply HomogeneousLocalization.val_injective (Submonoid.powers g)
    rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk',
      IsLocalization.mk'_eq_zero_iff]
    exact ⟨m, hZero⟩
  exact isRegular_iff_eq_zero_of_mul.mpr
    ⟨hCancel, fun a ha => hCancel a ((mul_comm t a).trans ha)⟩

end WP.AlgebraicGeometry
