import Papers.WP.Proof.AlgebraicGeometry.TwoGeneratorCotangentResolutionComparison
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.Flat

/-! Base change of any genuine two-generator cotangent resolution to an
actual common étale refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
  [Algebra K B] [Algebra B C] [Algebra K C] [IsScalarTower K B C] [Algebra.Etale B C]

private abbrev V (B : Type) := Fin 2 → B
private abbrev relationMap (w : V B) := LinearMap.toSpanSingleton B (V B) w
private abbrev hCoords (B C : Type) [CommRing B] [CommRing C] [Algebra B C] :=
  (((Pi.basisFun B (Fin 2)).baseChange C).equivFun : C ⊗[B] V B ≃ₗ[C] V C)

variable (C)

/-- On an actual étale refinement, transport the original two
differential generators to the genuine absolute Kähler module. -/
def actualEtaleTwoGeneratorProjection (P : V B →ₗ[B] Ω[B⁄K]) : V C →ₗ[C] Ω[C⁄K] :=
  ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B C).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.lTensor C C P)).comp (hCoords B C).symm.toLinearMap

/-- The original relation has the actual scalar-extended coefficients. -/
def actualEtaleTwoGeneratorRelation (w : V B) : V C := fun i => algebraMap B C (w i)

omit [Algebra.Etale B C] in
private theorem relationChange (w : V B) (s : C) :
    hCoords B C
      (TensorProduct.AlgebraTensorModule.lTensor C C (relationMap w)
        ((TensorProduct.AlgebraTensorModule.rid B C C).symm s)) =
      s • actualEtaleTwoGeneratorRelation C w := by
  ext i
  rw [TensorProduct.AlgebraTensorModule.rid_symm_apply,
    TensorProduct.AlgebraTensorModule.lTensor_tmul, LinearMap.toSpanSingleton_apply_one,
    Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, Pi.basisFun_repr]
  simp only [actualEtaleTwoGeneratorRelation, Pi.smul_apply, smul_eq_mul,
    Algebra.smul_def, mul_comm]

/-- The original surjectivity on differentials is preserved on the
actual étale refinement. -/
theorem actualEtaleTwoGeneratorProjection_surjective (P : V B →ₗ[B] Ω[B⁄K])
    (hP : Function.Surjective P) :
    Function.Surjective (actualEtaleTwoGeneratorProjection C P) :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B C).surjective.comp
    ((LinearMap.lTensor_surjective C hP).comp (hCoords B C).symm.surjective)

/-- Flatness on the actual étale refinement preserves the original
kernel equality. -/
theorem actualEtaleTwoGeneratorProjection_ker (P : V B →ₗ[B] Ω[B⁄K]) (w : V B)
    (h : P.ker = LinearMap.range (relationMap w)) :
    (actualEtaleTwoGeneratorProjection C P).ker =
      LinearMap.range (relationMap (actualEtaleTwoGeneratorRelation C w)) := by
  let L := TensorProduct.AlgebraTensorModule.lTensor C C (relationMap w)
  let D₀ := TensorProduct.AlgebraTensorModule.lTensor C C P
  let φ := hCoords B C
  let θ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B C
  let e := TensorProduct.AlgebraTensorModule.rid B C C
  have hExact : Function.Exact L D₀ :=
    Module.Flat.lTensor_exact C (LinearMap.exact_iff.mpr h)
  ext x
  change θ (D₀ (φ.symm x)) = 0 ↔ ∃ t, t • actualEtaleTwoGeneratorRelation C w = x
  rw [map_eq_zero_iff θ θ.injective, hExact]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := e.symm.surjective s
    exact ⟨t, (relationChange C w t).symm.trans ((congrArg φ hs).trans (φ.apply_symm_apply x))⟩
  · rintro ⟨t, rfl⟩
    exact ⟨e.symm t, φ.injective ((relationChange C w t).trans (φ.apply_symm_apply _).symm)⟩

/-- Flatness on the actual étale refinement also preserves the
rank-one injection of the relation. -/
theorem actualEtaleTwoGeneratorRelation_injective (w : V B)
    (h : Function.Injective (relationMap w)) :
    Function.Injective (relationMap (actualEtaleTwoGeneratorRelation C w)) := by
  let L := TensorProduct.AlgebraTensorModule.lTensor C C (relationMap w)
  let φ := hCoords B C
  let e := TensorProduct.AlgebraTensorModule.rid B C C
  have hL : Function.Injective L := Module.Flat.lTensor_preserves_injective_linearMap _ h
  intro s t he
  apply e.symm.injective
  apply hL
  apply φ.injective
  change φ (L (e.symm s)) = φ (L (e.symm t))
  exact (relationChange C w s).trans (he.trans (relationChange C w t).symm)

end WP.AlgebraicGeometry
