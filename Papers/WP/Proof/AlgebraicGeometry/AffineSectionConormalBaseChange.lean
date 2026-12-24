import Mathlib.RingTheory.Ideal.CotangentBaseChange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! The actual affine marked section conormal commutes with arbitrary base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 350000

open TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] (ε : S →ₐ[R] R)

private abbrev augmentationIdeal : Ideal S := RingHom.ker ε.toRingHom

private theorem augmentationPart_mem (x : S) :
    x - algebraMap R S (ε x) ∈ augmentationIdeal ε := by
  rw [RingHom.mem_ker]
  change ε (x - algebraMap R S (ε x)) = 0
  simp

private def augmentationPart : S →ₗ[R] augmentationIdeal ε where
  toFun x := ⟨x - algebraMap R S (ε x), augmentationPart_mem ε x⟩
  map_add' x y := by
    apply Subtype.ext
    change x + y - algebraMap R S (ε (x + y)) =
      (x - algebraMap R S (ε x)) + (y - algebraMap R S (ε y))
    rw [map_add, map_add]
    abel
  map_smul' r x := by
    apply Subtype.ext
    change r • x - algebraMap R S (ε (r • x)) = r • (x - algebraMap R S (ε x))
    rw [map_smul, smul_sub]
    simp only [Algebra.smul_def, map_mul, Algebra.algebraMap_self, RingHom.id_apply]

private def augmentationCotangentProjection :
    (S ⧸ ((augmentationIdeal ε) ^ 2).restrictScalars R) →ₗ[R] (augmentationIdeal ε).Cotangent := by
  let I := augmentationIdeal ε
  let projection : S →ₗ[R] I.Cotangent :=
    (I.toCotangent.restrictScalars R).comp (augmentationPart ε)
  have hzero : (I ^ 2).restrictScalars R ≤ LinearMap.ker projection := by
    intro x hx
    change x ∈ I ^ 2 at hx
    have h : ε x = 0 := RingHom.mem_ker.mp (Ideal.pow_le_self two_ne_zero hx : x ∈ I)
    change I.toCotangent (augmentationPart ε x) = 0
    rw [Ideal.toCotangent_eq_zero]
    change x - algebraMap R S (ε x) ∈ I ^ 2
    simpa [h] using hx
  exact ((I ^ 2).restrictScalars R).liftQ projection hzero

private theorem augmentationCotangentProjection_comp :
    (augmentationCotangentProjection ε).comp
      ((augmentationIdeal ε).cotangentToQuotientSquare.restrictScalars R) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (augmentationIdeal ε).toCotangent_surjective z
  have hx : ε x = 0 := RingHom.mem_ker.mp x.property
  change (augmentationCotangentProjection ε)
    ((augmentationIdeal ε).cotangentToQuotientSquare ((augmentationIdeal ε).toCotangent x)) =
      (augmentationIdeal ε).toCotangent x
  rw [Ideal.toCotangent_to_quotient_square]
  change (augmentationIdeal ε).toCotangent (augmentationPart ε x) =
    (augmentationIdeal ε).toCotangent x
  congr 1
  apply Subtype.ext
  change (x : S) - algebraMap R S (ε x) = x
  simp [hx]

/-- The canonical conormal base-change map of an augmented affine algebra
is an isomorphism for any base algebra. The section splits the inclusion
of its conormal module in its first infinitesimal neighbourhood. -/
def augmentedTensorCotangentEquiv :
    T ⊗[R] (augmentationIdeal ε).Cotangent ≃ₗ[T]
      ((augmentationIdeal ε).map
        (Algebra.TensorProduct.includeRight.toRingHom : S →+* T ⊗[R] S)).Cotangent := by
  let I := augmentationIdeal ε
  let a : S →+* T ⊗[R] S := Algebra.TensorProduct.includeRight.toRingHom
  let f : (I.map a).Cotangent →ₗ[T] (T ⊗[R] S) ⧸ (I.map a) ^ 2 :=
    (Ideal.cotangentToQuotientSquare _).restrictScalars T
  let g : T ⊗[R] I.Cotangent →ₗ[T] T ⊗[R] (S ⧸ I ^ 2) :=
    AlgebraTensorModule.lTensor T T (I.cotangentToQuotientSquare.restrictScalars R)
  let Q : T ⊗[R] (S ⧸ I ^ 2) ≃ₐ[T] (T ⊗[R] S) ⧸ (I.map a) ^ 2 :=
    (Algebra.TensorProduct.tensorQuotientEquiv _ _ _ _).trans
      (Ideal.quotientEquivAlgOfEq T (Ideal.map_pow _ _ _))
  have hComp : f ∘ₗ I.tensorCotangentHom R T = Q.toLinearMap ∘ₗ g := by
    ext z
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective z
    change f (I.tensorCotangentHom R T ((1 : T) ⊗ₜ[R] I.toCotangent x)) =
      Q (g ((1 : T) ⊗ₜ[R] I.toCotangent x))
    rw [Ideal.tensorCotangentHom_tmul, one_smul]
    rfl
  have hG : Function.Injective g := by
    let s := AlgebraTensorModule.lTensor T T (augmentationCotangentProjection ε)
    apply Function.LeftInverse.injective (g := s)
    intro z
    change (s ∘ₗ g) z = z
    have hid : s ∘ₗ g = LinearMap.id := by
      rw [show s ∘ₗ g = AlgebraTensorModule.lTensor T T
        ((augmentationCotangentProjection ε).comp
          (I.cotangentToQuotientSquare.restrictScalars R)) by
        exact (AlgebraTensorModule.lTensor_comp _ _).symm]
      rw [augmentationCotangentProjection_comp, AlgebraTensorModule.lTensor_id]
    rw [hid, LinearMap.id_apply]
  refine LinearEquiv.ofBijective (I.tensorCotangentHom R T) ⟨?_, I.tensorCotangentHom_surjective R T⟩
  apply Function.Injective.of_comp (f := f)
  rw [← LinearMap.coe_comp, hComp, LinearMap.coe_comp]
  exact Q.injective.comp hG

theorem augmentedTensorCotangentEquiv_tmul (t : T) (x : augmentationIdeal ε) :
    augmentedTensorCotangentEquiv (T := T) ε (t ⊗ₜ[R] (augmentationIdeal ε).toCotangent x) =
      t • ((augmentationIdeal ε).map
        (Algebra.TensorProduct.includeRight.toRingHom : S →+* T ⊗[R] S)).toCotangent
          ⟨1 ⊗ₜ[R] (x : S), Ideal.mem_map_of_mem _ x.property⟩ :=
  Ideal.tensorCotangentHom_tmul _ _ _ _ _

/-- Extend the given augmentation and identify `T ⊗[R] R` with `T`. -/
def baseChangedAugmentation : T ⊗[R] S →ₐ[T] T :=
  (Algebra.TensorProduct.rid R T T).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id T T) ε)

@[simp]
theorem baseChangedAugmentation_tmul (t : T) (s : S) :
    baseChangedAugmentation ε (t ⊗ₜ[R] s) = ε s • t := by
  change (Algebra.TensorProduct.rid R T T)
    (Algebra.TensorProduct.map (AlgHom.id T T) ε (t ⊗ₜ[R] s)) = ε s • t
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.rid_tmul]

/-- Extending the original augmentation ideal gives the full augmentation
ideal of the base-changed affine algebra. -/
theorem map_augmentationIdeal_eq_ker_baseChangedAugmentation :
    (RingHom.ker ε.toRingHom).map
      (Algebra.TensorProduct.includeRight.toRingHom : S →+* T ⊗[R] S) =
        RingHom.ker (baseChangedAugmentation (T := T) ε).toRingHom := by
  have hSurj : Function.Surjective ε := fun r => ⟨algebraMap R S r, by simp⟩
  have hTensor : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id T T) ε).toRingHom =
      (RingHom.ker ε.toRingHom).map
        (Algebra.TensorProduct.includeRight.toRingHom : S →+* T ⊗[R] S) :=
    Algebra.TensorProduct.lTensor_ker (A := T) ε hSurj
  have hRid : Function.Injective (Algebra.TensorProduct.rid R T T).toAlgHom.toRingHom :=
    (Algebra.TensorProduct.rid R T T).injective
  change _ = RingHom.ker ((Algebra.TensorProduct.rid R T T).toAlgHom.toRingHom.comp
    (Algebra.TensorProduct.map (AlgHom.id T T) ε).toRingHom)
  rw [RingHom.ker_comp_of_injective _ hRid]
  exact hTensor.symm

/-- The base change of the conormal at a section of an affine algebra is
the conormal of the actual base-changed section. -/
def actualAugmentedCotangentBaseChange :
    T ⊗[R] (RingHom.ker ε.toRingHom).Cotangent ≃ₗ[T]
      (RingHom.ker (baseChangedAugmentation (T := T) ε).toRingHom).Cotangent := by
  rw [← map_augmentationIdeal_eq_ker_baseChangedAugmentation (T := T) ε]
  exact augmentedTensorCotangentEquiv (T := T) ε

end WP.AlgebraicGeometry.MarkedCurves
