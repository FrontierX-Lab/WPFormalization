import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A homogeneous ideal quotient inherits the actual image grading. The
constructive decomposition is descended from the original direct sum. -/
noncomputable section
namespace WP.Geometry.HomogeneousQuotient
open DirectSum

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (I : Ideal A)

def component (n : ℕ) : Submodule R (A ⧸ I) :=
  (𝒜 n).map (Ideal.Quotient.mkₐ R I).toLinearMap

instance imageGradedMonoid : SetLike.GradedMonoid (component 𝒜 I) where
  one_mem := by
    refine ⟨1, SetLike.one_mem_graded 𝒜, ?_⟩
    exact (Ideal.Quotient.mkₐ R I).map_one
  mul_mem i j x y := by
    rintro ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, SetLike.mul_mem_graded ha hb, ?_⟩
    exact (Ideal.Quotient.mkₐ R I).map_mul a b

def componentMap (n : ℕ) : 𝒜 n →ₗ[R] component 𝒜 I n :=
  ((Ideal.Quotient.mkₐ R I).toLinearMap.comp (𝒜 n).subtype).codRestrict _
    (fun x => ⟨x.val, x.property, rfl⟩)

def preDecompose : A →ₗ[R] ⨁ n, component 𝒜 I n :=
  (DirectSum.lmap (componentMap 𝒜 I)).comp (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem preDecompose_zero_of_mem (hI : I.IsHomogeneous 𝒜) {a : A} (ha : a ∈ I) :
    preDecompose 𝒜 I a = 0 := by
  ext n
  change Ideal.Quotient.mk I (DirectSum.decompose 𝒜 a n : A) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI n ha)

theorem coe_preDecompose (a : A) :
    DirectSum.coeLinearMap (component 𝒜 I) (preDecompose 𝒜 I a) = Ideal.Quotient.mk I a := by
  have hc : DirectSum.coeLinearMap (component 𝒜 I) ∘ₗ DirectSum.lmap (componentMap 𝒜 I) =
      (Ideal.Quotient.mkₐ R I).toLinearMap ∘ₗ DirectSum.coeLinearMap 𝒜 := by
    ext i x : 2
    rfl
  have hh := LinearMap.congr_fun hc (DirectSum.decompose 𝒜 a)
  change DirectSum.coeLinearMap (component 𝒜 I) (preDecompose 𝒜 I a) =
    Ideal.Quotient.mk I ((DirectSum.decompose 𝒜).symm (DirectSum.decompose 𝒜 a)) at hh
  rw [Equiv.symm_apply_apply] at hh
  exact hh

def quotientDecompose (hI : I.IsHomogeneous 𝒜) : (A ⧸ I) →+ ⨁ n, component 𝒜 I n where
  toFun := Quotient.lift (fun a => preDecompose 𝒜 I a) (by
    intro a b hab
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact preDecompose_zero_of_mem 𝒜 I hI
      (Ideal.Quotient.eq.mp (Quotient.sound hab)))
  map_zero' := (preDecompose 𝒜 I).map_zero
  map_add' x y := by
    refine Quotient.inductionOn₂' x y ?_
    intro a b
    exact (preDecompose 𝒜 I).map_add a b

theorem quotientDecompose_mk (hI : I.IsHomogeneous 𝒜) (a : A) :
    quotientDecompose 𝒜 I hI (Ideal.Quotient.mk I a) = preDecompose 𝒜 I a := rfl

theorem quotientDecompose_of (hI : I.IsHomogeneous 𝒜) (i : ℕ) (x : component 𝒜 I i) :
    quotientDecompose 𝒜 I hI x.val = DirectSum.of (fun n => component 𝒜 I n) i x := by
  rcases x with ⟨x, a, ha, rfl⟩
  have hm := congrArg (DirectSum.lmap (componentMap 𝒜 I))
    (DirectSum.decompose_of_mem 𝒜 ha)
  rw [DirectSum.lmap_of] at hm
  exact hm

@[instance_reducible]
def quotientGradedAlgebra (hI : I.IsHomogeneous 𝒜) : GradedAlgebra (component 𝒜 I) where
  __ := imageGradedMonoid 𝒜 I
  decompose' := quotientDecompose 𝒜 I hI
  left_inv x := by
    refine Quotient.inductionOn' x ?_
    intro a
    exact coe_preDecompose 𝒜 I a
  right_inv x := by
    have hh : (quotientDecompose 𝒜 I hI).comp
        (DirectSum.coeAddMonoidHom (component 𝒜 I)) = AddMonoidHom.id _ := by
      ext i a : 2
      simpa only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
        AddMonoidHom.id_apply] using quotientDecompose_of 𝒜 I hI i a
    exact DFunLike.congr_fun hh x

end WP.Geometry.HomogeneousQuotient
