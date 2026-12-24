import Papers.WP.Proof.AlgebraicGeometry.ActualStructureCechAugmentationBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleAffineBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleAffineFlat

/-! Affine scalar extension transports every term and differential of the
actual augmented structure Čech complex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TensorProduct
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.AlgebraicGeometry.AffineH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev O (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

private theorem structureUnit_isQuasicoherent (X : Scheme.{0}) : (O X).IsQuasicoherent := by
  let A := X.ringCatSheaf
  let e := coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit A)
  exact (SheafOfModules.isQuasicoherent A).prop_of_iso e
    (inferInstance : (SheafOfModules.free (R := A) PUnit).IsQuasicoherent)

variable {R : Type} [CommRing R] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
  {m : ℕ} (U : Fin m → X.Opens) (hU : ∀ i, IsAffineOpen (U i))

include hU in
/-- The actual augmentation and the original affine structure cochains are termwise flat. -/
theorem actualStructureAugmentedOrderedCech_flat [X.IsSeparated] [Flat q] (n : ℕ) :
    Module.Flat R ((actualStructureAugmentedOrderedCech q U).X n) := by
  cases n with
  | zero =>
    change Module.Flat R R
    infer_instance
  | succ n =>
    change Module.Flat R
      ((actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor q).obj (O X)) U).X n)
    apply actualFiniteOrderedCechComplex_flat
    intro s _
    exact actualGroundFramedAffineSections_flat q (IsAffineOpen.iInf (fun i => hU (s i)))
      (Scheme.Modules.restrictUnitIso (⨅ i, U (s i)).ι)

variable {K : Type} [CommRing K] [Algebra R K] {Y : Scheme.{0}}
  {p : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
  (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K)))) [X.IsSeparated]

private abbrev V (i : Fin m) := g ⁻¹ᵁ U i

/-- Each original augmented structure Čech term after tensoring is the
actual term over the Cartesian pullback. This also applies to residue fields. -/
def actualStructureAugmentedCechCartesianEquiv (n : ℕ) :
    K ⊗[R] (actualStructureAugmentedOrderedCech q U).X n ≃ₗ[K]
      (actualStructureAugmentedOrderedCech p (V U (g := g))).X n := by
  cases n with
  | zero =>
    exact AlgebraTensorModule.rid R K K
  | succ n =>
    let : (O X).IsQuasicoherent := structureUnit_isQuasicoherent X
    exact LinearEquiv.ofBijective
      (actualGroundPullbackOrderedCechTensor q p g H.w (O X) (O Y) (unitPullbackIso g).hom U n)
      (actualGroundPullbackOrderedCechTensor_bijective q p g H.w (O X) (O Y)
        (unitPullbackIso g).hom U n (fun s =>
          actualGroundPullbackSectionTensor_bijective_of_affine H (O X) (O Y)
            (unitPullbackIso g).hom (⨅ i, U (s.val i)) (IsAffineOpen.iInf (fun i => hU (s.val i)))))

/-- The literal scalar-extended differential becomes the actual differential
on the Cartesian cover, including the original augmentation. -/
theorem actualStructureAugmentedCechCartesianEquiv_d (n : ℕ)
    (z : K ⊗[R] (actualStructureAugmentedOrderedCech q U).X n) :
    actualStructureAugmentedCechCartesianEquiv q U hU H (n + 1)
        (AlgebraTensorModule.lTensor K K
          ((actualStructureAugmentedOrderedCech q U).d n (n + 1)).hom z) =
      (actualStructureAugmentedOrderedCech p (V U (g := g))).d n (n + 1)
        (actualStructureAugmentedCechCartesianEquiv q U hU H n z) := by
  cases n with
  | zero =>
    rw [actualStructureAugmentedOrderedCech_d_zero, actualStructureAugmentedOrderedCech_d_zero]
    exact actualStructureOrderedCechAugmentation_baseChange q p g H.w U z
  | succ n =>
    rw [actualStructureAugmentedOrderedCech_d_succ, actualStructureAugmentedOrderedCech_d_succ]
    exact actualGroundPullbackOrderedCechTensor_differential q p g H.w (O X) (O Y)
      (unitPullbackIso g).hom U n z

end WP.AlgebraicGeometry.MarkedCurves
