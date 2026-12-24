import Papers.WP.Proof.AlgebraicGeometry.ActualNilpotentQuotientBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSoclePositiveSections

/-! A lifted homogeneous basis is again a basis in the two affine charts.
Only flatness of the original family and nilpotence of the ideal are needed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.SocleCover
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A : Type} [CommRing A] {U : X.Opens} {ι : Type}

/-- The monomials obtained by multiplying the primitive vectors by powers of the
pencil coordinate form an unrestricted module basis on this chart. -/
def ChartBasis (q : X ⟶ Spec (CommRingCat.of A)) (g : Γ(X, U)) (x : ι → Γ(X, U)) : Prop :=
  letI : Algebra A Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  ∃ b : Basis (ι × ℕ) A Γ(X, U), ∀ j n, b (j, n) = x j * g ^ n

variable {I : Ideal A} (hn : IsNilpotent I)
    {q : X ⟶ Spec (CommRingCat.of A)} [Flat q]
    {i : Z ⟶ X} {r : Z ⟶ Spec (CommRingCat.of (A ⧸ I))}
    (h : IsPullback i r q (Spec.algebraMap A (A ⧸ I)))

include hn h in
theorem lift_chart_basis (ha : IsAffineOpen U) {W : Z.Opens} (hw : i ⁻¹ᵁ U = W)
    (G : Γ(X, U)) (x : ι → Γ(X, U))
    (g : Γ(Z, W)) (y : ι → Γ(Z, W)) (hg : i.appLE U W hw.ge G = g)
    (hx : ∀ j, i.appLE U W hw.ge (x j) = y j) (hb : ChartBasis r g y) :
    ChartBasis q G x := by
  subst W
  rw [i.appLE_eq_app] at hg hx
  let _ : Algebra A Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra (A ⧸ I) Γ(Z, i ⁻¹ᵁ U) := (affineGroundConstants r (i ⁻¹ᵁ U)).hom.toAlgebra
  let _ : Module.Flat A Γ(X, U) := flat_scalars q ha
  let E := (affineSectionTensorEquiv h U ha).toLinearEquiv
  obtain ⟨b, he⟩ := hb
  let v : ι × ℕ → Γ(X, U) := fun j => x j.1 * G ^ j.2
  have ht (j : ι × ℕ) : 1 ⊗ₜ[A] v j = (b.map E.symm) j := by
    apply E.injective
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
    change affineSectionTensorEquiv h U ha (1 ⊗ₜ[A] (x j.1 * G ^ j.2)) = b (j.1, j.2)
    rw [affineSectionTensorEquiv_tmul, map_one, one_mul, map_mul, map_pow, hg, hx, he]
  obtain ⟨a, hA⟩ := NilpotentBasis.lift I hn v (b.map E.symm) ht
  exact ⟨a, fun j n => hA (j, n)⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
