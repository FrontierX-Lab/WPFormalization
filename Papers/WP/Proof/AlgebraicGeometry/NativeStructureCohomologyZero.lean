import Papers.WP.Proof.AlgebraicGeometry.ProjectiveCurveDimensionAndPresentation

/-! Original coefficient actions on native cohomology and the degree-zero LINEAR comparison. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace WP.AlgebraicGeometry.CurveGenus
open WP.Geometry AffineH1 ProjectiveH1
variable {K : Type u} [Field K] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of K))

/-- The original structure sheaf with its structural K-action, in every degree.
No finiteness or vanishing in unproved higher degrees is asserted. -/
def nativeStructureCohomology (n : ℕ) : ModuleCat.{u} K :=
  letI := structureHasExt X
  letI : Module K ((structureAb X).H n) :=
    cohomologyModule (structureModuleSheaf X (GroundSections.constants q).hom) n
  ModuleCat.of K ((structureAb X).H n)

theorem coefficientAction_top (a : K) (s : Γ(X, ⊤)) :
    (coefficientAction (structureModuleSheaf X (GroundSections.constants q).hom) a).hom.app
      (op ⊤) s = GroundSections.constants q a * s := by
  change (X.presheaf.map ((initialOpOfTerminal isTerminalTop).to (op ⊤)))
    (GroundSections.constants q a) * s = _
  have hi : (initialOpOfTerminal isTerminalTop).to (op (⊤ : X.Opens)) = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [hi, X.presheaf.map_id]
  rfl

/-- Naturality of the original native degree-zero comparison proves K-linearity
for the actual structural action; it is not an arbitrary action on its vector space. -/
def degreeZeroSectionsEquiv :
    letI := GroundSections.groundAlgebra q
    nativeStructureCohomology q 0 ≃ₗ[K] Γ(X, ⊤) := by
  letI := GroundSections.groundAlgebra q
  letI := structureHasExt X
  refine { __ := Sheaf.H.equiv₀ (structureAb X) isTerminalTop, map_smul' := ?_ }
  intro a x
  exact (Sheaf.H.equiv₀_naturality isTerminalTop
    (coefficientAction (structureModuleSheaf X (GroundSections.constants q).hom) a) x).symm.trans
      (coefficientAction_top q a _)

def degreeZeroGroundEquiv (h0 : Function.Bijective (GroundSections.constants q)) :
    nativeStructureCohomology q 0 ≃ₗ[K] K := by
  letI := GroundSections.groundAlgebra q
  exact (degreeZeroSectionsEquiv q).trans (GroundSections.constantsEquiv q h0).toLinearEquiv.symm

theorem degreeZero_finite (h0 : Function.Bijective (GroundSections.constants q)) :
    Module.Finite K (nativeStructureCohomology q 0) :=
  Module.Finite.of_surjective (degreeZeroGroundEquiv q h0).symm.toLinearMap
    (degreeZeroGroundEquiv q h0).symm.surjective

theorem degreeZero_finrank (h0 : Function.Bijective (GroundSections.constants q)) :
    Module.finrank K (nativeStructureCohomology q 0) = 1 := by
  simpa only [Module.finrank_self] using (degreeZeroGroundEquiv q h0).finrank_eq

variable (K) (L : Type u) [Field L] (ρ : Polynomial K →+* L)

theorem conic_degreeOne_eq : nativeStructureCohomology (ProjectiveNode.structureMorphism K) 1 =
    NodalH1.conicH1 K := rfl

theorem line_degreeOne_eq :
    nativeStructureCohomology (NonzeroProjectiveLine.lineStructureMorphism K) 1 =
      ProjectiveH1.lineH1 K := rfl

theorem fieldFibre_degreeOne_eq :
    nativeStructureCohomology (GeneralFieldFibre.structureMorphism K L ρ) 1 =
      ProjectiveH1.fieldFibreH1 K L ρ := rfl

theorem conic_degreeZero_finite :
    Module.Finite K (nativeStructureCohomology (ProjectiveNode.structureMorphism K) 0) :=
  degreeZero_finite _ (NodalConicSections.constants_bijective K)

theorem conic_degreeZero_finrank :
    Module.finrank K (nativeStructureCohomology (ProjectiveNode.structureMorphism K) 0) = 1 :=
  degreeZero_finrank _ (NodalConicSections.constants_bijective K)

theorem line_degreeZero_finite : Module.Finite K
    (nativeStructureCohomology (NonzeroProjectiveLine.lineStructureMorphism K) 0) :=
  degreeZero_finite _ (ProjectiveLineSections.constants_bijective K)

theorem line_degreeZero_finrank : Module.finrank K
    (nativeStructureCohomology (NonzeroProjectiveLine.lineStructureMorphism K) 0) = 1 :=
  degreeZero_finrank _ (ProjectiveLineSections.constants_bijective K)

theorem fieldFibre_degreeZero_finite : Module.Finite L
    (nativeStructureCohomology (GeneralFieldFibre.structureMorphism K L ρ) 0) :=
  degreeZero_finite _ (FieldFibreSections.constants_bijective K L ρ)

theorem fieldFibre_degreeZero_finrank : Module.finrank L
    (nativeStructureCohomology (GeneralFieldFibre.structureMorphism K L ρ) 0) = 1 :=
  degreeZero_finrank _ (FieldFibreSections.constants_bijective K L ρ)

end WP.AlgebraicGeometry.CurveGenus
