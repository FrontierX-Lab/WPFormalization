import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalStructureDuality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A genuine rational point supplies a linear evaluation of the actual
canonical sections in their original affine frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  (q : X ⟶ Spec (CommRingCat.of K))
  (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  {x : X} (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ q = 𝟙 _)
  (hU : ⊤ ≤ s ⁻¹ᵁ (A x).originalOpen)

private abbrev U {q : X ⟶ Spec (CommRingCat.of K)}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) (x : X) := (A x).originalOpen
private abbrev M {q : X ⟶ Spec (CommRingCat.of K)}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) := actualCanonicalModuleAtlasLine A
private abbrev G (q : X ⟶ Spec (CommRingCat.of K))
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) :=
  (affineGroundModuleSheafFunctor q).obj (M A)
private abbrev ρ {q : X ⟶ Spec (CommRingCat.of K)}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) {x : X}
    (s : Spec (CommRingCat.of K) ⟶ X) (hU : ⊤ ≤ s ⁻¹ᵁ U A x) :=
  s.appLE (U A x) ⊤ hU ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom

include hs in
omit [X.IsSeparated] in
private theorem ground_evaluation (k : K) :
    ρ A s hU (affineGroundConstants q (U A x) k) = k := by
  let e := Scheme.ΓSpecIso (CommRingCat.of K)
  have h : affineGroundConstants q (U A x) ≫ ρ A s hU = 𝟙 _ := by
    change e.inv ≫ q.appLE ⊤ (U A x) _ ≫ s.appLE (U A x) ⊤ hU ≫ e.hom = _
    rw [← Category.assoc (q.appLE _ _ _) (s.appLE _ _ _) e.hom,
      Scheme.Hom.appLE_comp_appLE, hs]
    have hId : Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of K))) ⊤ ⊤ (by simp) = 𝟙 _ := by
      unfold Scheme.Hom.appLE
      rw [Scheme.Hom.id_app, Category.id_comp]
      let T : (Spec (CommRingCat.of K)).Opens := ⊤
      change (Spec (CommRingCat.of K)).presheaf.map ((𝟙 T).op) = _
      exact (Spec (CommRingCat.of K)).presheaf.map_id (op T)
    rw [hId, Category.id_comp, Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom h k

/-- Evaluate the actual global canonical section at an original rational
point contained in the original affine frame, using its genuine ground. -/
def actualCanonicalGlobalSectionAtRationalPoint :
    (G q A).obj.obj (op ⊤) →ₗ[K] K := by
  let m := ((G q A).obj.map (homOfLE (le_top : U A x ≤ ⊤)).op).hom
  let E := actualCanonicalModuleAtlasLine_sectionFrame A (le_refl (U A x))
  let r := ρ A s hU
  refine
    { toFun := fun z => r (E (m z))
      map_add' := fun a b => by rw [map_add, map_add, map_add]
      map_smul' := fun k z => ?_ }
  change r (E (m (k • z))) = k * r (E (m z))
  rw [map_smul]
  have hk := affineGroundModuleSheafFunctor_smul q (M A) (U A x) k (m z)
  rw [hk, E.map_smul, smul_eq_mul, map_mul, ground_evaluation q A s hs hU k]

/-- In original arithmetic genus at least two there is a nonzero
genuine canonical section vanishing in the actual rational fibre. -/
theorem exists_actualCanonicalGlobalSectionVanishingAtRationalPoint_of_genus_ge_two
    [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsReduced X] {g : ℕ}
    (P : PrestableFieldFibre q g) (hg : 2 ≤ g) :
    ∃ z : (G q A).obj.obj (op ⊤), z ≠ 0 ∧
      actualCanonicalGlobalSectionAtRationalPoint q A s hs hU z = 0 := by
  let E := actualCanonicalGlobalSectionAtRationalPoint q A s hs hU
  let := P.finiteH1
  obtain ⟨e⟩ := exists_actualPrestableCanonicalGlobalSectionsEquivNativeH1Dual q P A
  let : Module.Finite K ((G q A).obj.obj (op ⊤)) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  change ∃ z : (G q A).obj.obj (op ⊤), z ≠ 0 ∧ E z = 0
  by_contra! h
  have hi : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    exact not_not.mp (fun hz' => h z hz' hz)
  have hn := LinearMap.finrank_le_finrank_of_injective hi
  rw [actualPrestableCanonicalGlobalSections_finrank q P A, Module.finrank_self] at hn
  omega

end WP.AlgebraicGeometry.MarkedCurves
