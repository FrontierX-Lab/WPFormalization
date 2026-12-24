import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveGaugeParameterClosure
import Papers.WP.Proof.AlgebraicGeometry.ActualConstantWeightedProjectiveFieldTest

/-! The normalized affine matrix parameters act on the literal projective schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {n : ℕ} (d : ℕ)

private abbrev G := weightedHomogeneousSubmodule K (fun _ : Fin n => d)
local notation "W" => G (K := K) (n := n) d
local instance projectiveGaugeParameterActionGrading :
    GradedAlgebra W :=
  weightedGradedAlgebra _ _

private abbrev ground := gradedProjToCoefficients W
private abbrev fieldAction (m : ActualInverseMatrixCoordinates K n) :=
  actualWeightedProjectiveMatrixIso d m.val.1 m.val.2 m.property.1 m.property.2

variable {Ω : Type} (M : Ω → ActualInverseMatrixCoordinates K n)

private abbrev D := actualProjectiveGaugeParameterClosure M
private abbrev U := actualProjectiveGaugeParameterMatrix M (AlgHom.id K (D M))

/-- The literal projective matrix action at any point of the original parameter closure. -/
abbrev actualProjectiveGaugeParameterAction {T : Type} [CommRing T] [Algebra K T]
    (t : D M →ₐ[K] T) :=
  let m := actualProjectiveGaugeParameterMatrix M t
  actualConstantWeightedProjectiveMatrixIso (K := K) d m.val.1 m.val.2
    m.property.1 m.property.2

/-- The literal universal projective matrix action over the closure of the field parameters. -/
abbrev actualProjectiveGaugeUniversalAction :=
  actualProjectiveGaugeParameterAction d M (AlgHom.id K (D M))

/-- The original projective action at a parameter point is the same ambient
action after the actual Cartesian coefficient test. -/
theorem actualProjectiveGaugeParameterAction_natural {T : Type} [CommRing T] [Algebra K T]
    (t : D M →ₐ[K] T) :
    (actualProjectiveGaugeParameterAction d M t).hom ≫
        actualConstantSchemeTestMorphism (ground (K := K) (n := n) d) t =
      actualConstantSchemeTestMorphism (ground (K := K) (n := n) d) t ≫
        (actualProjectiveGaugeUniversalAction d M).hom := by
  let m := U M
  let v : ActualInverseMatrixCoordinates T n :=
    ⟨(m.val.1.map t, m.val.2.map t),
      actualProjectiveMatrix_mul_eq_one_of_ringHom t.toRingHom _ _ m.property.1,
      actualProjectiveMatrix_mul_eq_one_of_ringHom t.toRingHom _ _ m.property.2⟩
  have hv : v = actualProjectiveGaugeParameterMatrix M t := by
    apply Subtype.ext
    exact (actualProjectiveGaugeParameterMatrix_comp M (AlgHom.id K (D M)) t).symm
  have h₀ := actualConstantWeightedProjectiveMatrixIso_natural d t
    m.val.1 m.val.2 m.property.1 m.property.2
  have h₁ : ∀ m : ActualInverseMatrixCoordinates T n,
      m = actualProjectiveGaugeParameterMatrix M t →
      actualConstantWeightedProjectiveMatrixIso (K := K) d m.val.1 m.val.2 m.property.1
        m.property.2 = actualProjectiveGaugeParameterAction d M t := by
    rintro m rfl
    rfl
  have he := h₁ v hv
  change (actualConstantWeightedProjectiveMatrixIso (K := K) d v.val.1 v.val.2
    v.property.1 v.property.2).hom ≫ _ = _ at h₀
  rwa [he] at h₀

/-- Specialization at a field point recovers the matrix of that point. -/
theorem actualProjectiveGaugeUniversalAction_fieldTest (x : Ω) :
    let t := actualConstantSchemeFieldTest (ground (K := K) (n := n) d)
      (actualProjectiveGaugeParameterClosureTest M x)
    (fieldAction d (M x)).hom ≫ t = t ≫ (actualProjectiveGaugeUniversalAction d M).hom := by
  let x₀ := actualProjectiveGaugeParameterClosureTest M x
  let m := U M
  let v : ActualInverseMatrixCoordinates K n :=
    ⟨(m.val.1.map x₀, m.val.2.map x₀),
      actualProjectiveMatrix_mul_eq_one_of_ringHom x₀.toRingHom _ _ m.property.1,
      actualProjectiveMatrix_mul_eq_one_of_ringHom x₀.toRingHom _ _ m.property.2⟩
  have hv : v = M x := by
    apply Subtype.ext
    exact (actualProjectiveGaugeParameterMatrix_comp M (AlgHom.id K (D M)) x₀).symm.trans
      (congrArg Subtype.val (actualProjectiveGaugeParameterMatrix_of_test M x))
  have h₀ := actualConstantWeightedProjectiveMatrixIso_fieldTest d x₀
    m.val.1 m.val.2 m.property.1 m.property.2
  change (fieldAction d v).hom ≫ _ = _ at h₀
  rwa [hv] at h₀

end WP.AlgebraicGeometry.MarkedCurves
