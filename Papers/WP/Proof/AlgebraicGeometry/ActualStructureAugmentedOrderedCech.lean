import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleOrderedCech

/-! The actual finite ordered structure Čech complex with its original
affine scalar augmentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of R))

private abbrev O := SheafOfModules.unit X.ringCatSheaf
private abbrev F := (affineGroundModuleSheafFunctor q).obj (O (X := X))

/-- Actual global structure constants are a linear map over the original base ring. -/
def actualStructureGlobalConstants : R →ₗ[R] (F q).obj.obj (op ⊤) where
  toFun r := GroundSections.constants q r
  map_add' r s := map_add (GroundSections.constants q).hom r s
  map_smul' r s := by
    have hs := affineGroundModuleSheafFunctor_smul q (O (X := X)) ⊤ r
      (GroundSections.constants q s)
    have h : WP.AlgebraicGeometry.CurveGenus.affineGroundConstants q ⊤ =
        GroundSections.constants q := by
      rw [WP.AlgebraicGeometry.CurveGenus.affineGroundConstants, GroundSections.constants]
      exact congrArg (fun f => (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f) q.appLE_eq_app
    have hh := congrArg
      (fun f : CommRingCat.of R ⟶ Γ(X, ⊤) => f r * GroundSections.constants q s) h
    exact (map_mul (GroundSections.constants q).hom r s).trans (hs.trans hh).symm

variable {m : ℕ} (U : Fin m → X.Opens)

private abbrev C := actualFiniteOrderedCechComplex (F q) U

/-- The scalar augmentation is the restriction of actual constants to the original cover. -/
def actualStructureOrderedCechAugmentation : R →ₗ[R] (C q U).X 0 :=
  (actualFiniteOrderedCech_topCochain (F q) U).comp (actualStructureGlobalConstants q)

/-- The genuine section constants followed by the first ordered differential vanish. -/
theorem actualStructureOrderedCechAugmentation_cycle (r : R) :
    (C q U).d 0 1 (actualStructureOrderedCechAugmentation q U r) = 0 :=
  actualFiniteOrderedCech_topCochain_cycle (F q) U (actualStructureGlobalConstants q r)

private abbrev augmentedTerm : ℕ → ModuleCat R
  | 0 => ModuleCat.of R R
  | n + 1 => (C q U).X n

private abbrev augmentedDiff : ∀ n, augmentedTerm q U n ⟶ augmentedTerm q U (n + 1)
  | 0 => ModuleCat.ofHom (actualStructureOrderedCechAugmentation q U)
  | n + 1 => (C q U).d n (n + 1)

/-- Degree zero is the original affine ground. Subsequent degrees are the
literal ordered structure Čech cochains on the original scheme. -/
def actualStructureAugmentedOrderedCech : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (augmentedTerm q U) (augmentedDiff q U) (by
    intro n
    cases n with
    | zero =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      exact actualStructureOrderedCechAugmentation_cycle q U r
    | succ n =>
      exact (C q U).d_comp_d n (n + 1) (n + 2))

/-- The first actual differential is the original augmentation by constants. -/
theorem actualStructureAugmentedOrderedCech_d_zero :
    (actualStructureAugmentedOrderedCech q U).d 0 1 =
      ModuleCat.ofHom (actualStructureOrderedCechAugmentation q U) :=
  CochainComplex.of_d (augmentedTerm q U) (augmentedDiff q U) 0

/-- The subsequent actual differentials are the unaltered ordered restriction maps. -/
theorem actualStructureAugmentedOrderedCech_d_succ (n : ℕ) :
    (actualStructureAugmentedOrderedCech q U).d (n + 1) (n + 2) = (C q U).d n (n + 1) :=
  CochainComplex.of_d (augmentedTerm q U) (augmentedDiff q U) (n + 1)

end WP.AlgebraicGeometry.MarkedCurves
