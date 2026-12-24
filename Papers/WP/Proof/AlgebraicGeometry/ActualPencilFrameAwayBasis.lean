import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameAffineReadout
import Papers.WP.Proof.AlgebraicGeometry.HomogeneousAwayDirectLimit

/-! Dehomogenized ratios of the frame on an actual projective chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad.Frame

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A} [GradedAlgebra G]
    {s t : A} (B : Frame K G s t d o) (hs : s ∈ G 1) (ht : t ∈ G 1)

private abbrev scalar (G : ℕ → Submodule K A) [GradedAlgebra G] (t : A) :=
  (fromZeroRingHom G (Submonoid.powers t)).comp (algebraMap K (G 0))

local instance : Algebra K (Away G t) := (scalar G t).toAlgebra

include B in
theorem numerator_injective (n : ℕ) : Function.Injective (homogeneousAwayNumerator G ht n) := by
  intro x y h
  apply sub_eq_zero.mp
  have hz := (map_sub (homogeneousAwayNumerator G ht n) x y).trans (sub_eq_zero.mpr h)
  have hh := congrArg (HomogeneousLocalization.val (𝒜 := G)) hz
  change (Away.mk G ht n (x - y).val _).val = _ at hh
  rw [val_zero, Away.val_mk, ← Localization.mk_zero (1 : Submonoid.powers t),
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hh
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := hh
  exact B.cancel_power n k _ (by simpa [mul_comm] using hk)

theorem numerator_monomial (n : ℕ) (r : Monomial d n) :
    homogeneousAwayNumerator G ht n (B.basis n r) =
      Away.mk G ht (d r.val.1) (B.v r.val.1) (by simpa using B.mem r.val.1) *
        Away.mk G ht 1 s (by simpa using hs) ^ r.val.2 := by
  apply HomogeneousLocalization.val_injective
  change (Away.mk G ht n (B.basis n r).val _).val = _
  simp only [val_mul, val_pow, Away.val_mk, Localization.mk_pow, Localization.mk_mul, B.apply,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one]
  change t ^ d r.val.1 * t ^ r.val.2 * (_ * t ^ _) = _
  rw [← pow_add, mul_comm (t ^ _) (_ * t ^ _), mul_assoc, ← pow_add,
    Nat.sub_add_cancel r.property, mul_comm]

theorem away_basis :
    ∃ b : Basis (ι × ℕ) K (Away G t), ∀ i n,
      b (i, n) = Away.mk G ht (d i) (B.v i) (by simpa using B.mem i) *
        Away.mk G ht 1 s (by simpa using hs) ^ n := by
  refine B.affine_readout (homogeneousAwayNumerator G ht)
    (Away.mk G ht 1 s (by simpa using hs))
    (fun i => Away.mk G ht (d i) (B.v i) (by simpa using B.mem i))
    (B.numerator_injective ht) ?_ (B.numerator_monomial hs ht)
  intro z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective G ht z
  exact ⟨n, ⟨a, by simpa using ha⟩, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad.Frame
