import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechFiniteFromComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechNativeH1
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! Finite first cohomology descends through an actual dominant finite
scheme map when the defects on the original affine charts are finite. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X Y : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X)

private abbrev Sec (U : X.Opens) := (affineGroundStructureModuleSheaf q).obj.obj (op U)
private abbrev Tgt :=
  (TopCat.Sheaf.pushforward (ModuleCat K) f.base).obj (affineGroundStructureModuleSheaf (f ≫ q))
private abbrev Part (U : X.Opens) := (Tgt q f).obj.obj (op U)

/-- The actual coefficient map of the scheme morphism, using the original
structure sheaf scalar actions on both opens. -/
def actualGroundStructureSectionMap (U : X.Opens) : Sec q U →ₗ[K] Part q f U where
  __ := (f.app U).hom.toAddMonoidHom
  map_smul' k a := by
    have hConst : affineGroundConstants q U ≫ f.app U =
        affineGroundConstants (f ≫ q) (f ⁻¹ᵁ U) := by
      rw [f.app_eq_appLE]
      simp only [affineGroundConstants, Category.assoc, Scheme.Hom.appLE_comp_appLE]
    let a₀ : Γ(X, U) := a
    change (f.app U) ((affineGroundConstants q U) k * a₀) =
      (affineGroundConstants (f ≫ q) (f ⁻¹ᵁ U)) k * (f.app U) a₀
    rw [map_mul]
    exact congrArg (· * f.app U a₀) (ConcreteCategory.congr_hom hConst k)

/-- The structure sheaf comparison over the original scheme and ground. -/
def actualGroundStructureSheafMap : affineGroundStructureModuleSheaf q ⟶ Tgt q f where
  hom := {
    app V := ConcreteCategory.ofHom (C := ModuleCat K) (X := Sec q V.unop)
      (Y := Part q f V.unop) (actualGroundStructureSectionMap q f V.unop)
    naturality := by
      intro V W i
      apply ConcreteCategory.hom_ext
      intro x
      exact ConcreteCategory.congr_hom (f.c.naturality i) x }

set_option maxHeartbeats 900000 in
-- Compare the literal ordered complexes and the two native structure cohomologies.
/-- A finite dominant map to the actual reduced curve transfers finite native
H¹ back to the original curve once each affine chart defect is finite. -/
theorem actualNativeStructureH1_finite_of_finiteDominantChartDefect
    [IsFinite f] [IsDominant f] [IsReduced X] {m : ℕ}
    (U : Fin m → X.Opens) (hCov : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (hDefect : ∀ i, Module.Finite K (Part q f (U i) ⧸
      (actualGroundStructureSectionMap q f (U i)).range))
    [Module.Finite K (nativeStructureCohomology (f ≫ q) 1)] :
    Module.Finite K (nativeStructureCohomology q 1) := by
  let μ := actualGroundStructureSheafMap q f
  let : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  let eY := actualFiniteOrderedCechPushforwardHomologyOneEquivNativeStructure f q U hCov hAff
  let : Module.Finite K ((actualFiniteOrderedCechComplex (Tgt q f) U).homology 1) :=
    Module.Finite.equiv eY.symm
  let (s : {s : Fin 1 → Fin m // StrictMono s}) : Module.Finite K
      ((Tgt q f).obj.obj (op (⨅ i, U (s.val i))) ⧸
        (μ.hom.app (op (⨅ i, U (s.val i)))).hom.range) := by
    have h : (⨅ i, U (s.val i)) = U (s.val 0) := by
      apply le_antisymm (iInf_le _ (0 : Fin 1))
      exact le_iInf fun j => by rw [Subsingleton.elim j 0]
    rw [h]
    exact hDefect (s.val 0)
  let : Module.Finite K
      ((actualFiniteOrderedCechComplex (affineGroundStructureModuleSheaf q) U).homology 1) :=
    actualOrderedCechHomologyOne_finite_of_finiteChartDefect μ U
      (fun s => f.app_injective (⨅ i, U (s.val i)))
  exact Module.Finite.equiv (actualFiniteOrderedCechHomologyOneEquivNativeStructure q U hCov hAff)

end WP.AlgebraicGeometry.MarkedCurves
