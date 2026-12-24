import Papers.WP.Proof.AlgebraicGeometry.ActualPencilDirectionScalar

/-! Linearity of every coefficient, tested on actual sections of the affine pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

open PencilGrad Variation


open WP.AlgebraicGeometry.CurveGenus TrivSqZeroExt
open scoped DualNumber

variable {X Y Z : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of ℂ)}
    {p : Y ⟶ Spec (CommRingCat.of ℂ[ε])} {t : Z ⟶ Spec (CommRingCat.of Two)}
    {j : Y ⟶ X} {k : Z ⟶ X}
    (H : IsPullback j p q (Spec.algebraMap ℂ ℂ[ε]))
    (G : IsPullback k t q (Spec.algebraMap ℂ Two))
    {U : X.Opens} (hU : IsAffineOpen U)

def coefficient (s : Γ(Z, k ⁻¹ᵁ U)) (L : Direction) :=
  ((expand H hU).symm (restrictDir H G L U s)).snd

theorem coefficient_add (s z : Γ(Z, k ⁻¹ᵁ U)) (L : Direction) :
    coefficient H G hU (s + z) L = coefficient H G hU s L + coefficient H G hU z L := by
  unfold coefficient
  rw [map_add, map_add, snd_add]

theorem coefficient_tensor (x : Two) (y : Γ(X, U)) (L : Direction) :
    coefficient H G hU (affineGroundConstants t (k ⁻¹ᵁ U) x * k.app U y) L =
      affineGroundConstants q U (L x.snd) * y := by
  rw [coefficient, map_mul, restrictDir_base, restrictDir_const, expand_const H hU,
    jet, RingEquiv.symm_apply_apply, snd_map]
  rfl

theorem coefficient_linear (s : Γ(Z, k ⁻¹ᵁ U)) (L N : Direction) (c : ℂ) :
    letI : Algebra ℂ Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
    coefficient H G hU s (L + c • N) = coefficient H G hU s L + c • coefficient H G hU s N := by
  let _ : Algebra ℂ Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra Two Γ(Z, k ⁻¹ᵁ U) := (affineGroundConstants t (k ⁻¹ᵁ U)).hom.toAlgebra
  obtain ⟨v, rfl⟩ := (affineSectionTensorEquiv G U hU).surjective s
  induction v using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, coefficient_add, coefficient_add, coefficient_add, ha, hb, smul_add]
    abel
  | tmul x y =>
    rw [affineSectionTensorEquiv_tmul, coefficient_tensor, coefficient_tensor,
      coefficient_tensor, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      map_add, map_mul, add_mul, mul_assoc, Algebra.smul_def]
    rfl

theorem coefficient_eq (s : Γ(Z, k ⁻¹ᵁ U)) {L : Direction} {x u : Γ(X, U)}
    (hs : restrictDir H G L U s = jet H hU x u) : coefficient H G hU s L = u := by
  rw [coefficient, hs, jet, RingEquiv.symm_apply_apply]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
