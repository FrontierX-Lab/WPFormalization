import Papers.WP.Proof.Geometry.Node.ProjectiveNodalConicGlobalSections

/-! Global sections on every literal field-point fibre of the original family.
The algebra structure is the one induced by the original ground morphism;
the independently defined four original marks give its inverse evaluation. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.FieldFibreSections
open AlgebraicGeometry CategoryTheory Polynomial
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

@[instance_reducible] def groundAlgebra :
    Algebra L Γ(GeneralFieldFibre.Fibre K L ρ, ⊤) :=
  GroundSections.groundAlgebra (GeneralFieldFibre.structureMorphism K L ρ)

theorem constants_bijective : Function.Bijective
    (GroundSections.constants (GeneralFieldFibre.structureMorphism K L ρ)) := by
  by_cases h0 : GeneralFieldFibre.scalarValue K L ρ = 0
  · let I := GeneralFibreGlobal.zeroFibreIso K L ρ h0
    have hg : I.inv ≫ GeneralFieldFibre.structureMorphism K L ρ =
        ProjectiveNode.structureMorphism L := GeneralFibreGlobal.zeroFibreIso_inv_ground K L ρ h0
    apply GroundSections.constants_bijective_of_iso I _ (ProjectiveNode.structureMorphism L)
      _ (NodalConicSections.constants_bijective L)
    rw [← hg, Iso.hom_inv_id_assoc]
  · let I := GeneralFibreGlobal.nonzeroFibreIso K L ρ h0
    have hg : I.inv ≫ GeneralFieldFibre.structureMorphism K L ρ =
        NonzeroProjectiveLine.lineStructureMorphism L :=
      GeneralFibreGlobal.nonzeroFibreIso_inv_ground K L ρ h0
    apply GroundSections.constants_bijective_of_iso I _ (NonzeroProjectiveLine.lineStructureMorphism L)
      _ (ProjectiveLineSections.constants_bijective L)
    rw [← hg, Iso.hom_inv_id_assoc]

def globalSectionsEquiv :
    letI := groundAlgebra K L ρ
    L ≃ₐ[L] Γ(GeneralFieldFibre.Fibre K L ρ, ⊤) :=
  GroundSections.constantsEquiv _ (constants_bijective K L ρ)

theorem globalSectionsEquiv_apply (a : L) : globalSectionsEquiv K L ρ a =
    GroundSections.constants (GeneralFieldFibre.structureMorphism K L ρ) a := rfl

theorem fieldMark_evaluation (i : Fin 4) (s : Γ(GeneralFieldFibre.Fibre K L ρ, ⊤)) :
    letI := groundAlgebra K L ρ
    GroundSections.evaluation (GeneralMarkedFibre.fieldMark K L ρ i) s =
      (globalSectionsEquiv K L ρ).symm s :=
  GroundSections.evaluation_eq_symm _ (constants_bijective K L ρ) _
    (GeneralMarkedFibre.fieldMark_ground K L ρ i) s

theorem fieldMark_zero_evaluation (s : Γ(GeneralFieldFibre.Fibre K L ρ, ⊤)) :
    letI := groundAlgebra K L ρ
    GroundSections.evaluation (GeneralMarkedFibre.fieldMark K L ρ 0) s =
      (globalSectionsEquiv K L ρ).symm s := fieldMark_evaluation K L ρ 0 s

theorem moduleFinite :
    letI := groundAlgebra K L ρ
    Module.Finite L Γ(GeneralFieldFibre.Fibre K L ρ, ⊤) := by
  letI := groundAlgebra K L ρ
  exact Module.Finite.of_surjective (globalSectionsEquiv K L ρ).toLinearMap
    (globalSectionsEquiv K L ρ).surjective

theorem finrank_eq_one :
    letI := groundAlgebra K L ρ
    Module.finrank L Γ(GeneralFieldFibre.Fibre K L ρ, ⊤) = 1 := by
  letI := groundAlgebra K L ρ
  letI := moduleFinite K L ρ
  simpa only [Module.finrank_self] using (globalSectionsEquiv K L ρ).toLinearEquiv.finrank_eq.symm

theorem finite_and_finrank_one :
    letI := groundAlgebra K L ρ
    Module.Finite L Γ(GeneralFieldFibre.Fibre K L ρ, ⊤) ∧
      Module.finrank L Γ(GeneralFieldFibre.Fibre K L ρ, ⊤) = 1 :=
  ⟨moduleFinite K L ρ, finrank_eq_one K L ρ⟩

def complexGlobalSectionsEquiv (ρ : Polynomial ℂ →+* ℂ) :
    letI := groundAlgebra ℂ ℂ ρ
    ℂ ≃ₐ[ℂ] Γ(GeneralFieldFibre.Fibre ℂ ℂ ρ, ⊤) := globalSectionsEquiv ℂ ℂ ρ
end WP.Geometry.FieldFibreSections
