import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjScalarChange
import Mathlib.Algebra.DirectSum.Decomposition

/-! Scalar change of each actual homogeneous component of the marked incidence algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct WP.Geometry.NodeAlgebra
open scoped TensorProduct

universe w

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

private def componentProjection {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (G : ℕ → Submodule R M) [DirectSum.Decomposition G] (n : ℕ) : M →ₗ[R] G n :=
  (DirectSum.component R ℕ (fun i => G i) n).comp (DirectSum.decomposeLinearEquiv G).toLinearMap

private theorem componentProjection_coe {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (G : ℕ → Submodule R M) [DirectSum.Decomposition G] (n : ℕ) (x : G n) :
    componentProjection G n x.val = x := by
  change DirectSum.decompose G x.val n = x
  rw [DirectSum.decompose_coe, DirectSum.of_eq_same]

variable {B : Type w} [CommRing B] (u v : B)

local instance degreewiseOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev Q := GradedIncidenceAlgebra u v
private abbrev G := gradedIncidenceGrading u v

local instance degreewiseIncidenceQuotientCommRing : CommRing (Q u v) :=
  Ideal.Quotient.commRing (gradedIncidenceIdeal u v)
local instance degreewiseIncidenceGradedAlgebra : GradedAlgebra (G u v) := gradedIncidenceQuotientGradedAlgebra u v

variable (S : Type w) [CommRing S] [Algebra (A u v) S]

private abbrev Q' := ExtendedGradedIncidenceAlgebra u v S
private abbrev H := extendedGradedIncidenceGrading u v S

local instance degreewiseExtendedGradedAlgebra : GradedAlgebra (H u v S) :=
  extendedGradedIncidenceQuotientGradedAlgebra u v S

private theorem tensorSubtype_injective (n : ℕ) :
    Function.Injective (AlgebraTensorModule.lTensor S S (G u v n).subtype) := by
  have h : (AlgebraTensorModule.lTensor S S (componentProjection (G u v) n)).comp
      (AlgebraTensorModule.lTensor S S (G u v n).subtype) = LinearMap.id := by
    apply AlgebraTensorModule.ext
    intro s x
    change s ⊗ₜ[A u v] componentProjection (G u v) n x.val = s ⊗ₜ[A u v] x
    rw [componentProjection_coe]
  exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun h x)

private theorem scalarChange_tmul (s : S) (x : Q u v) :
    gradedIncidenceAlgebraScalarChange u v S (s ⊗ₜ[A u v] x) = s • gradedIncidenceAlgebraScalarChangeMap u v S x := by
  rw [show s ⊗ₜ[A u v] x = s • ((1 : S) ⊗ₜ[A u v] x) by simp [TensorProduct.smul_tmul'], map_smul]
  rfl

private theorem degreeProjection_commutes (n : ℕ) :
    ((gradedIncidenceAlgebraScalarChange u v S).toLinearMap.comp
      (AlgebraTensorModule.lTensor S S (G u v n).subtype)).comp
      (AlgebraTensorModule.lTensor S S (componentProjection (G u v) n)) =
    ((H u v S n).subtype.comp (componentProjection (H u v S) n)).comp
      (gradedIncidenceAlgebraScalarChange u v S).toLinearMap := by
  apply AlgebraTensorModule.ext
  intro s x
  change gradedIncidenceAlgebraScalarChange u v S (s ⊗ₜ[A u v] (componentProjection (G u v) n x).val) =
    (componentProjection (H u v S) n (gradedIncidenceAlgebraScalarChange u v S (s ⊗ₜ[A u v] x))).val
  rw [scalarChange_tmul, scalarChange_tmul, map_smul]
  exact congrArg (fun y : Q' u v S => s • y)
    ((gradedIncidenceAlgebraScalarChangeMap u v S).map_directSumDecompose (x := x) (i := n))

private def degreeChangeMap (n : ℕ) : S ⊗[A u v] G u v n →ₗ[S] H u v S n :=
  ((gradedIncidenceAlgebraScalarChange u v S).toLinearMap.comp (AlgebraTensorModule.lTensor S S (G u v n).subtype)).codRestrict
    (H u v S n) (by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul s x => exact gradedIncidenceAlgebraScalarChange_mem u v S n s x.property
      | add z z' hz hz' => rw [map_add]; exact (H u v S n).add_mem hz hz')

/-- Each homogeneous component of the actual incidence algebra commutes with coefficient change. -/
def gradedIncidenceDegreeScalarChange (n : ℕ) : S ⊗[A u v] G u v n ≃ₗ[S] H u v S n :=
  LinearEquiv.ofBijective (degreeChangeMap u v S n) (by
    constructor
    · intro x y h
      apply tensorSubtype_injective u v S n
      apply (gradedIncidenceAlgebraScalarChange u v S).injective
      exact congrArg Subtype.val h
    · intro y
      obtain ⟨z, hz⟩ := (gradedIncidenceAlgebraScalarChange u v S).surjective y.val
      refine ⟨AlgebraTensorModule.lTensor S S (componentProjection (G u v) n) z, Subtype.ext ?_⟩
      have h := LinearMap.congr_fun (degreeProjection_commutes u v S n) z
      change gradedIncidenceAlgebraScalarChange u v S
        (AlgebraTensorModule.lTensor S S (G u v n).subtype
          (AlgebraTensorModule.lTensor S S (componentProjection (G u v) n) z)) =
            (componentProjection (H u v S) n (gradedIncidenceAlgebraScalarChange u v S z)).val at h
      change gradedIncidenceAlgebraScalarChange u v S
        (AlgebraTensorModule.lTensor S S (G u v n).subtype
          (AlgebraTensorModule.lTensor S S (componentProjection (G u v) n) z)) = y.val
      rw [h, hz, componentProjection_coe])

/-- The component equivalence is the original scalar-change map on every homogeneous pure tensor. -/
theorem gradedIncidenceDegreeScalarChange_tmul (n : ℕ) (s : S) (x : G u v n) :
    (gradedIncidenceDegreeScalarChange u v S n (s ⊗ₜ[A u v] x)).val =
      s • gradedIncidenceAlgebraScalarChangeMap u v S x.val :=
  scalarChange_tmul u v S s x.val

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
