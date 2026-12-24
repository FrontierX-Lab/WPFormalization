import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineTable
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilStandardTable

/-! Degree bounds on the primitive generators imply surjectivity of
the first twisted difference over arbitrary commutative rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad
open WP.AlgebraicGeometry.MarkedCurves.SocleCover

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {A ι : Type} [CommRing A] {d : ι → ℕ} {o : ι}


namespace AffineFrame

private theorem divide_shift {T : Type} [CommRing T] {u v : T} (h : u * v = 1)
    (a b : ℕ) (he : a ≤ b + 1) :
    u ^ a * v ^ b = u * v ^ (b + 1 - a) := by
  let l := b + 1 - a
  have ht : u ^ l * v ^ l = 1 := by rw [← mul_pow, h, one_pow]
  calc
    _ = u ^ (a + l) * v ^ (b + l) := by
      rw [pow_add, pow_add, mul_mul_mul_comm, ht, mul_one]
    _ = _ := by
      rw [show a + l = b + 1 by unfold l; omega, pow_succ', pow_add, mul_assoc, ← mul_assoc
        (u ^ b), ← mul_pow, h, one_pow, one_mul]

variable {R D T : Type} [CommRing R] [CommRing D] [CommRing T]
    [Algebra A R] [Algebra A D] [Algebra A T]
    {g : R} {f : D} {x : ι → R} {y : ι → D}

private theorem fill (b : Basis (ι × ℕ) A R) (hb : ∀ i n, b (i, n) = x i * g ^ n)
    (L : R →ₐ[A] T) (M : D →ₐ[A] T) (hr : L g * M f = 1)
    (hx : ∀ i, L (x i) = L g ^ d i * M (y i)) (hd : ∀ i, d i ≤ 2)
    (hl : letI := L.toRingHom.toAlgebra; IsLocalization.Away g T) (z : T) :
    ∃ a w, L g * M w - L a = z := by
  let _ := L.toRingHom.toAlgebra
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g z
  change z * L g ^ n = L a at ha
  have hc (i : ℕ) : L g ^ i * M f ^ i = 1 := by rw [← mul_pow, hr, one_pow]
  have he : L a * M f ^ n = z := by rw [← ha, mul_assoc, hc, mul_one]
  rw [← he]
  have hz : a ∈ Submodule.span A (Set.range b) := by rw [b.span_eq]; trivial
  clear ha he
  induction hz using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨⟨i,k⟩, rfl⟩ := ht
    rw [hb, map_mul, map_pow]
    by_cases h : n ≤ k
    · refine ⟨-(x i * g ^ (k - n)), 0, ?_⟩
      rw [map_neg, map_mul, map_pow, map_zero, mul_zero, zero_sub, neg_neg]
      rw [show k = k - n + n from (Nat.sub_add_cancel h).symm, Nat.add_sub_cancel,
        pow_add, mul_assoc, mul_assoc, hc, mul_one]
    · refine ⟨0, y i * f ^ (n + 1 - (d i + k)), ?_⟩
      rw [map_zero, sub_zero, map_mul, map_pow, hx]
      have hh := divide_shift hr (d i + k) n (by have := hd i; omega)
      rw [pow_add] at hh
      linear_combination -M (y i) * hh
  | zero => exact ⟨0, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨x₁, y₁, he₁⟩ := ha
    obtain ⟨x₂, y₂, he₂⟩ := hb
    exact ⟨x₁ + x₂, y₁ + y₂, by simp only [map_add, add_mul, mul_add, ← he₁, ← he₂]; ring⟩
  | smul r a _ ha =>
    obtain ⟨x₁, y₁, he₁⟩ := ha
    exact ⟨r • x₁, r • y₁, by rw [map_smul, map_smul, map_smul, smul_mul_assoc, ← he₁,
      smul_sub, mul_smul_comm]⟩

variable {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of A)}
    {C : Coordinates X} (B : AffineFrame q C d o)

include B in
theorem difference (hd : ∀ i, d i ≤ 2) : Difference C.g C.V 1 := by
  let _ : Algebra A Γ(X, C.U ⊓ C.V) := (affineGroundConstants q _).hom.toAlgebra
  let _ : Algebra A Γ(X, C.U) := (affineGroundConstants q _).hom.toAlgebra
  let _ : Algebra A Γ(X, C.V) := (affineGroundConstants q _).hom.toAlgebra
  obtain ⟨b, hb⟩ := B.basisU
  intro z
  simp only [pow_one]
  exact fill b hb (affineGroundRestriction q inf_le_left)
    (affineGroundRestriction q inf_le_right) (f := C.f) (y := B.y) C.reciprocal B.match_on hd
    (C.affineU.isLocalization_of_eq_basicOpen C.g (homOfLE inf_le_left) C.basicU.symm) z

end AffineFrame

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
