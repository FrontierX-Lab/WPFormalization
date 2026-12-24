import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAbsoluteAmbientCotangent
import Papers.WP.Proof.AlgebraicGeometry.TwoGeneratorCotangentResolutionComparison
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.AdjoinRoot

/-! The original equations of the actual monic projection charts give
the absolute rank-one/rank-two presentation of the source differentials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {K : Type} [CommRing K] {r : K[X]}

private abbrev A (r : K[X]) := Localization.Away r
private abbrev P (r : K[X]) := Polynomial (A r)
private abbrev B {r : K[X]} (p : P r) := AdjoinRoot p
private abbrev V (B : Type) := Fin 2 → B

variable (p : P r)

private instance monogenicQuotientAlgebra : Algebra (P r) (B p) :=
  (AdjoinRoot.mk p).toAlgebra

private instance monogenicQuotientTower : IsScalarTower K (P r) (B p) :=
  IsScalarTower.of_algebraMap_eq' rfl

private abbrev tensorCoordinates :=
  (((actualMonogenicAmbientCotangentBasis r).baseChange (B p)).equivFun :
    B p ⊗[P r] Ω[P r⁄K] ≃ₗ[B p] V (B p))

/-- The actual absolute chart differential map on the two ordered
ambient coordinates. -/
def actualMonogenicAbsoluteDifferentialProjection : V (B p) →ₗ[B p] Ω[B p⁄K] :=
  (KaehlerDifferential.mapBaseChange K (P r) (B p)).comp (tensorCoordinates p).symm.toLinearMap

/-- The actual differential of the original monic equation, in the
ordered outer and line coordinates. -/
def actualMonogenicAbsoluteDifferentialRelation : V (B p) :=
  tensorCoordinates p (1 ⊗ₜ D K (P r) p)

private theorem ambientDifferential_first (g : P r) :
    (actualMonogenicAmbientCotangentBasis r).repr (D K (P r) g) 0 = g.derivative := by
  let d := (Polynomial.derivative' (R := A r)).restrictScalars K
  let F := (actualMonogenicAmbientCotangentBasis r).repr
  have hF : (Finsupp.lapply 0 : (Fin 2 →₀ P r) →ₗ[P r] P r).comp F.toLinearMap =
      d.liftKaehlerDifferential := by
    apply (actualMonogenicAmbientCotangentBasis r).ext
    intro i
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
      actualMonogenicAmbientCotangentBasis_coordinate, Derivation.liftKaehlerDifferential_comp_D]
    fin_cases i
    · change (Finsupp.single (0 : Fin 2) (1 : P r)) 0 =
        d (actualMonogenicAmbientCoordinateMap r (MvPolynomial.X 0))
      rw [actualMonogenicAmbientCoordinateMap_zero]
      simp [d, Polynomial.derivative'_apply]
    · change (Finsupp.single (1 : Fin 2) (1 : P r)) 0 =
        d (actualMonogenicAmbientCoordinateMap r (MvPolynomial.X 1))
      rw [actualMonogenicAmbientCoordinateMap_one]
      simp [d]
  exact DFunLike.congr_fun hF (D K (P r) g) |>.trans (d.liftKaehlerDifferential_comp_D g)

/-- The first coefficient of the actual absolute relation is the
original monic derivative in the quotient ring. -/
theorem actualMonogenicAbsoluteDifferentialRelation_first :
    actualMonogenicAbsoluteDifferentialRelation p 0 = AdjoinRoot.mk p p.derivative := by
  rw [actualMonogenicAbsoluteDifferentialRelation, Module.Basis.equivFun_apply,
    Module.Basis.baseChange_repr_tmul, ambientDifferential_first]
  exact Algebra.smul_def _ _ |>.trans (mul_one _)

/-- Every absolute source differential is represented by the two
actual ambient coordinate differentials. -/
theorem actualMonogenicAbsoluteDifferentialProjection_surjective :
    Function.Surjective (actualMonogenicAbsoluteDifferentialProjection p) :=
  (KaehlerDifferential.mapBaseChange_surjective K (P r) (B p)
    (AdjoinRoot.mk_surjective (g := p))).comp (tensorCoordinates p).symm.surjective

private theorem tensorRelation_mul (a : P r) :
    (1 : B p) ⊗ₜ[P r] D K (P r) (p * a) =
      AdjoinRoot.mk p a • ((1 : B p) ⊗ₜ[P r] D K (P r) p) := by
  rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul]
  change (AdjoinRoot.mk p p * 1) ⊗ₜ[P r] D K (P r) a +
    (AdjoinRoot.mk p a * 1) ⊗ₜ[P r] D K (P r) p = _
  simp only [AdjoinRoot.mk_self, TensorProduct.zero_tmul, zero_add, mul_one]
  simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

set_option maxHeartbeats 900000 in
-- Expand the actual quotient algebra and coefficient tensor at the given monic equation.
/-- The single genuine monic differential generates the kernel of the
actual absolute source differential map. -/
theorem actualMonogenicAbsoluteDifferentialProjection_ker :
    LinearMap.ker (actualMonogenicAbsoluteDifferentialProjection p) =
      LinearMap.range (LinearMap.toSpanSingleton (B p) (V (B p))
        (actualMonogenicAbsoluteDifferentialRelation p)) := by
  have hExact := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
    K (P r) (B p) (AdjoinRoot.mk_surjective (g := p))
  ext v
  change KaehlerDifferential.mapBaseChange K (P r) (B p) ((tensorCoordinates p).symm v) = 0 ↔ _
  rw [hExact]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ z
    have hx : AdjoinRoot.mk p x = 0 := x.property
    obtain ⟨a, ha⟩ := AdjoinRoot.mk_eq_zero.mp hx
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent, ha, tensorRelation_mul] at hz
    refine ⟨AdjoinRoot.mk p a, ?_⟩
    have ev := congrArg (tensorCoordinates p) hz
    rw [LinearEquiv.apply_symm_apply, map_smul] at ev
    exact ev
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective b
    have ha : p * a ∈ RingHom.ker (algebraMap (P r) (B p)) := by
      change AdjoinRoot.mk p (p * a) = 0
      rw [map_mul, AdjoinRoot.mk_self, zero_mul]
    refine ⟨Ideal.toCotangent _ ⟨p * a, ha⟩, ?_⟩
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent, tensorRelation_mul]
    change AdjoinRoot.mk p a • ((1 : B p) ⊗ₜ[P r] D K (P r) p) =
      (tensorCoordinates p).symm
        (AdjoinRoot.mk p a • tensorCoordinates p ((1 : B p) ⊗ₜ[P r] D K (P r) p))
    rw [map_smul, LinearEquiv.symm_apply_apply]

/-- A regular original outer derivative makes the genuine conormal
relation a rank-one injection. -/
theorem actualMonogenicAbsoluteDifferentialRelation_injective
    (h : IsRegular (AdjoinRoot.mk p p.derivative)) :
    Function.Injective (LinearMap.toSpanSingleton (B p) (V (B p))
      (actualMonogenicAbsoluteDifferentialRelation p)) := by
  intro a b hab
  have he := congrFun hab 0
  change a * actualMonogenicAbsoluteDifferentialRelation p 0 =
    b * actualMonogenicAbsoluteDifferentialRelation p 0 at he
  rw [actualMonogenicAbsoluteDifferentialRelation_first] at he
  exact h.right he

/-- Any second actual rank-one/rank-two resolution of the same absolute
differential module has a unit transition on the genuine wedge maps. -/
theorem actualMonogenicAbsoluteDifferential_wedgeComparison
    (hp : IsRegular (AdjoinRoot.mk p p.derivative))
    (Q : V (B p) →ₗ[B p] Ω[B p⁄K]) (hQ : Function.Surjective Q) (w : V (B p))
    (hw : Function.Injective (LinearMap.toSpanSingleton (B p) (V (B p)) w))
    (hk : Q.ker = LinearMap.range (LinearMap.toSpanSingleton (B p) (V (B p)) w)) :
    ∃ u : (B p)ˣ, ∀ a b, actualMonogenicAbsoluteDifferentialProjection p a = Q b →
      rankTwoWedge b w = (u : B p) *
        rankTwoWedge a (actualMonogenicAbsoluteDifferentialRelation p) :=
  exists_wedgeComparisonUnit_of_commonCokernel _ Q
    (actualMonogenicAbsoluteDifferentialProjection_surjective p) hQ _ w
    (actualMonogenicAbsoluteDifferentialRelation_injective p hp) hw
    (actualMonogenicAbsoluteDifferentialProjection_ker p) hk

end WP.AlgebraicGeometry
