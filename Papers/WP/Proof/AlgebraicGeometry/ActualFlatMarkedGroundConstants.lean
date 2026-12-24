import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections
import Mathlib.RingTheory.Flat.Basic

/-! Constants on a flat original marked family are determined by its
actual injective scalar extension and the actual section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (hi : Function.Injective (algebraMap R K)) [Flat q]

include H hi

set_option maxHeartbeats 650000 in
-- Flatness of the original chart preserves the injection of original ground coefficients.
/-- An injective ground scalar change is injective on each actual affine
chart of a flat family. -/
theorem actualFlatAffineSections_app_injective (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Injective (g.app U) := by
  let A := Γ(X, U)
  let c := affineGroundConstants q U
  let : Algebra R A := c.hom.toAlgebra
  let : Algebra K Γ(Y, g ⁻¹ᵁ U) := (affineGroundConstants p (g ⁻¹ᵁ U)).hom.toAlgebra
  have h₀ : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have h₁ : (q.appLE ⊤ U (by simp)).hom.Flat := q.flat_appLE (isAffineOpen_top _) hU (by simp)
  let : Module.Flat R A := h₀.comp h₁
  let e := affineSectionTensorEquiv H U hU
  have hι : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A) :=
    Algebra.TensorProduct.includeRight_injective hi
  have h (a : A) : e (1 ⊗ₜ[R] a) = g.app U a := by
    rw [affineSectionTensorEquiv_tmul H U hU, map_one, one_mul]
  intro x y he
  exact hι (e.injective ((h x).trans (he.trans (h y).symm)))

set_option maxHeartbeats 900000 in
-- Apply the original sheaf condition to the honest affine coefficient maps.
/-- The actual global section restriction is injective under injective
scalar change of the original flat scheme. -/
theorem actualFlatGlobalSections_appTop_injective : Function.Injective g.appTop := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine X.IsSheaf.section_ext fun x hx ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUtop : U ≤ ⊤⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx (⊤ : X.Opens).isOpen
  refine ⟨U, hUtop, hxU, actualFlatAffineSections_app_injective H hi U hU ?_⟩
  rw [← ConcreteCategory.comp_apply, g.naturality, ConcreteCategory.comp_apply]
  change Y.presheaf.map _ (g.appTop s) = g.app U (X.presheaf.map _ 0)
  rw [hs, map_zero, map_zero, map_zero]

set_option maxHeartbeats 1100000 in
-- Compare evaluation by the actual section before and after the given Cartesian square.
/-- If every global function after an injective scalar change is a ground
constant, the same holds on the original flat family with an actual section. -/
theorem actualFlatMarkedFamily_constants_bijective_of_scalar
    (m : Spec (CommRingCat.of R) ⟶ X) (hm : m ≫ q = 𝟙 _)
    (hC : Function.Surjective (constants p)) : Function.Bijective (constants q) := by
  let u := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let m' := H.lift (u ≫ m) (𝟙 _) (by simp [u, Category.assoc, hm])
  have hg : m' ≫ g = u ≫ m := H.lift_fst _ _ _
  have hp : m' ≫ p = 𝟙 _ := H.lift_snd _ _ _
  have hEval : constants q ≫ evaluation m = 𝟙 _ := constants_evaluation q m hm
  have hEval' : constants p ≫ evaluation m' = 𝟙 _ := constants_evaluation p m' hp
  have hInj : Function.Injective (evaluation m') := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := hC x
    obtain ⟨b, rfl⟩ := hC y
    change (constants p ≫ evaluation m') a = (constants p ≫ evaluation m') b at hxy
    rw [hEval'] at hxy
    exact congrArg (constants p) hxy
  have hDiag : g.appTop ≫ evaluation m' =
      evaluation m ≫ CommRingCat.ofHom (algebraMap R K) := by
    dsimp only [WP.Geometry.GroundSections.evaluation]
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hg, Scheme.Hom.comp_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality]
    rfl
  have hLeft : Function.LeftInverse (evaluation m) (constants q) := by
    intro x
    change (constants q ≫ evaluation m) x = x
    rw [hEval]
    rfl
  refine ⟨hLeft.injective, ?_⟩
  intro x
  refine ⟨evaluation m x, actualFlatGlobalSections_appTop_injective H hi (hInj ?_)⟩
  change (g.appTop ≫ evaluation m') (constants q (evaluation m x)) =
    (g.appTop ≫ evaluation m') x
  rw [hDiag]
  change algebraMap R K (evaluation m (constants q (evaluation m x))) =
    algebraMap R K (evaluation m x)
  rw [hLeft]

end WP.AlgebraicGeometry.MarkedCurves
