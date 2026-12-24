import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeSum
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalStructureDuality
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalHomLaurentDual
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneEndomorphismUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineSectionAtRationalPoint

/-! The dimension of the first cohomology of the canonical line, by duality. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

open WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} {V : X.Opens} {U : Fin m → X.Opens}

open WP.Geometry WP.Geometry.ModuleHomSheaf WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

variable [IsAlgClosed K] [CharZero K] [X.IsSeparated] [AlgebraicGeometry.IsReduced X]
    {g : ℕ} (q : X ⟶ Spec (CommRingCat.of K))
    (P : PrestableFieldFibre q g) (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)

abbrev Forms {q : X ⟶ Spec (CommRingCat.of K)}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) :=
  (affineGroundModuleSheafFunctor q).obj (actualCanonicalModuleAtlasLine A)

abbrev Functions := affineGroundStructureModuleSheaf q

omit [IsAlgClosed K] [CharZero K] [X.IsSeparated] [AlgebraicGeometry.IsReduced X] in
theorem function_smul (U : X.Opens) (a : K) (x : Sec (Functions q) U) :
    (a • x : Sec (Functions q) U) = (affineGroundConstants q U a * (show Γ(X, U) from x) :
      Γ(X, U)) := by
  rfl

def functionsTop {K : Type} [Field K] {X : Scheme.{0}} {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (P : PrestableFieldFibre q g) :
    K ≃ₗ[K] Sec (Functions q) ⊤ := by
  let c := GroundSections.constants q
  let f := (initialOpOfTerminal isTerminalTop).to (op (⊤ : X.Opens))
  let u : K →ₗ[K] Sec (Functions q) ⊤ :=
    { __ := c.hom.toAddMonoidHom
      map_smul' := by
        intro a b
        change c (a * b) = X.presheaf.map f (c a) * c b
        have hf : f = 𝟙 (op (⊤ : X.Opens)) := Subsingleton.elim _ _
        rw [hf, X.presheaf.map_id]
        exact map_mul c.hom a b }
  exact LinearEquiv.ofBijective u P.constants

include P
set_option maxHeartbeats 880000 in
-- Compare the native cohomology to the field-dual of endomorphisms through the scalar isomorphism.
theorem forms_h1 :
    let T := actualNativeAffineModuleCohomology q (actualCanonicalModuleAtlasLine A) 1
    Module.Finite K T ∧ finrank K T = 1 := by
  let N := actualCanonicalModuleAtlasLine A
  let _ : N.IsLocallyFree := actualCanonicalModuleAtlasLine_locallyFree A
  let _ : N.IsQuasicoherent := inferInstance
  let T := actualNativeAffineModuleCohomology q N 1
  let W (i : X) := (A i).originalOpen
  let E (i : X) := actualOpenFrame_ofScheme (actualCanonicalModuleAtlasLine_frame A i)
  have hW : iSup W = ⊤ := by
    apply top_unique
    exact fun i _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨i, (A i).originalOpen_mem⟩
  obtain ⟨e⟩ := exists_actualPrestableCanonicalGlobalHomSectionsEquivNativeH1Dual q P A N W E hW
  let S := (affineGroundModuleSheafFunctor q).mapIso (actualRankOneEndomorphismUnitIso N W hW E)
  let t := (asIso (S.hom.hom.app (op ⊤))).toLinearEquiv
  let b : K ≃ₗ[K] Module.Dual K T :=
    (actualGroundUnitGlobalSectionsEquivConstants q P.constants).trans (t.symm.trans e)
  let _ : Module.Finite K (Module.Dual K T) :=
    Module.Finite.of_surjective b.toLinearMap b.surjective
  have hi : Function.Injective (Module.Dual.eval K T) := by
    intro x y h
    apply sub_eq_zero.mp
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun h φ
  let _ : Module.Finite K T := Module.Finite.of_injective _ hi
  exact ⟨inferInstance, Subspace.dual_finrank_eq.symm.trans
    (b.finrank_eq.symm.trans (Module.finrank_self K))⟩

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
