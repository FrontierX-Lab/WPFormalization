import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeZero
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechPushforward
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyZero

/-! Native degree-zero structure cohomology on the actual ordered cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry

namespace WP.AlgebraicGeometry.AffineH1

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

/-- At the actual top open, the structural ground action on sections
agrees with the coefficient action of native degree-zero cohomology. -/
def actualGroundTopSectionsNativeH0Equiv :
    (affineGroundStructureModuleSheaf q).obj.obj (op ⊤) ≃ₗ[K] nativeStructureCohomology q 0 := by
  let : Algebra K Γ(X, ⊤) := GroundSections.groundAlgebra q
  let e : (affineGroundStructureModuleSheaf q).obj.obj (op ⊤) ≃ₗ[K] Γ(X, ⊤) := {
    toFun := fun s => s
    invFun := fun s => s
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun c s => by
      let f := (initialOpOfTerminal isTerminalTop).to (op (⊤ : X.Opens))
      let t : Γ(X, ⊤) := s
      change X.presheaf.map f (GroundSections.constants q c) * t =
        GroundSections.constants q c * t
      have hf : f = 𝟙 (op (⊤ : X.Opens)) := Subsingleton.elim _ _
      rewrite [hf, X.presheaf.map_id]
      rfl }
  exact e.trans (degreeZeroSectionsEquiv q).symm

variable {m : ℕ} (U : Fin m → X.Opens) (hCover : iSup U = ⊤)

/-- The actual finite ordered Čech degree-zero comparison to native structure cohomology. -/
def actualFiniteOrderedCechHomologyZeroEquivNativeStructure :
    (actualFiniteOrderedCechComplex (affineGroundStructureModuleSheaf q) U).homology 0 ≃ₗ[K]
      nativeStructureCohomology q 0 :=
  (actualFiniteOrderedCechTopEquivHomologyZero
    (affineGroundStructureModuleSheaf q) U hCover).symm.trans
      (actualGroundTopSectionsNativeH0Equiv q)

/-- The actual pushforward Čech degree-zero comparison over the given inverse-image cover. -/
def actualFiniteOrderedCechPushforwardHomologyZeroEquivNativeStructure {Y : Scheme.{0}}
    (f : Y ⟶ X) :
    (actualFiniteOrderedCechComplex ((TopCat.Sheaf.pushforward (ModuleCat K) f.base).obj
      (affineGroundStructureModuleSheaf (f ≫ q))) U).homology 0 ≃ₗ[K]
      nativeStructureCohomology (f ≫ q) 0 :=
  ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) 0).mapIso
    (actualFiniteOrderedCechComplex_pushforwardIso f
      (affineGroundStructureModuleSheaf (f ≫ q)) U)).toLinearEquiv.trans
    (actualFiniteOrderedCechHomologyZeroEquivNativeStructure (f ≫ q) (fun i => f ⁻¹ᵁ U i)
      (f.iSup_preimage_eq_top hCover))

end WP.AlgebraicGeometry.AffineH1
