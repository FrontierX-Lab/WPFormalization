import Papers.WP.Proof.AlgebraicGeometry.ActualStructureModuleStalkResidue

/-! Global sections of the structural pushforward are the original
source global functions, with their original ground-field action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} {K : Type} [Field K]
  (f : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of K))

/-- The structural pushforward's genuine degree-zero sections are
the original algebra of source sections over the same field. -/
def structuralPushforwardGlobalSectionsLinearEquiv :
    letI := GroundSections.groundAlgebra (f ≫ q)
    (((groundModuleSheafFunctor q).obj ((Scheme.Modules.pushforward f).obj
      (SheafOfModules.unit X.ringCatSheaf))).presheaf.obj (op ⊤)) ≃ₗ[K] Γ(X, ⊤) := by
  letI := GroundSections.groundAlgebra (f ≫ q)
  refine { __ := AddEquiv.refl _, map_smul' := ?_ }
  intro c z
  let z' : Γ(X, ⊤) := z
  change f.appTop ((Y.presheaf.map ((initialOpOfTerminal isTerminalTop).to (op ⊤)))
      (GroundSections.constants q c)) * z' = GroundSections.constants (f ≫ q) c * z'
  have hi : (initialOpOfTerminal isTerminalTop).to (op (⊤ : Y.Opens)) = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [hi,Y.presheaf.map_id]
  exact congrArg (fun m : CommRingCat.of K ⟶ Γ(X, ⊤) => m c * z')
    (GroundSections.constants_naturality f q)

@[simp] theorem structuralPushforwardGlobalSectionsLinearEquiv_symm_one :
    letI := GroundSections.groundAlgebra (f ≫ q)
    (structuralPushforwardGlobalSectionsLinearEquiv f q).symm (1 : Γ(X, ⊤)) =
      (1 : Γ(X, f ⁻¹ᵁ ⊤)) := rfl

theorem structuralPushforwardResidue_globalSection (x : ↥X)
    (z : ((structuralPushforwardAdditivePresheaf f).obj (op ⊤))) :
    structuralPushforwardResidue f x ((structuralPushforwardAdditivePresheaf f).Γgerm (f x) z) =
      X.Γevaluation x z := by
  change structuralPushforwardResidue f x
      ((structuralPushforwardAdditivePresheaf f).germ ⊤ (f x) trivial z) = _
  rw [← ConcreteCategory.comp_apply, structuralPushforwardResidue_germ]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
