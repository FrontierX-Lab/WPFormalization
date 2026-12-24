import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteSupportSheafGerms
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalComponentDefectResidues
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalComponentDefectSupport

/-! Independent differences of actual component constants at every
overlap produce independent global sections of the actual defect. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {K : Type} [Field K] {n : ℕ}
  {q : X ⟶ Spec (CommRingCat.of K)}
  {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}
  (hStable : RationalComponentStable q s)
  [IsReduced X] [Finite (IrreducibleComponent X)]
  (hFinite : (irreducibleComponentOverlap X).Finite)
  (hClosed : ∀ x ∈ irreducibleComponentOverlap X, IsClosed ({x} : Set ↥X))

local notation "N" => ↥(irreducibleComponentOverlap X)
local notation "D" => actualRationalComponentDefect hStable
local notation "F" => (groundModuleSheafFunctor q).obj D

private def defectGlobalGermEquiv :
    ((F).presheaf.obj (op ⊤)) ≃ₗ[K] ((x : N) → (F).presheaf.stalk x.val) :=
  globalSectionGermsEquiv (F) hFinite hClosed (fun x hx =>
    groundModuleStalk_subsingleton_of_additive_zero q D x
      (actualRationalComponentDefect_stalk_zero_of_not_overlap hStable hx))

private def defectExtraBranchGerms :
    (Sigma (actualOverlapExtraBranches X) → K) →ₗ[K] ((x : N) → (F).presheaf.stalk x.val) where
  toFun c x := actualRationalComponentExtraBranchGerm hStable x (fun i => c ⟨x,i⟩)
  map_add' a b := by
    funext x
    exact map_add (actualRationalComponentExtraBranchGerm hStable x) _ _
  map_smul' t c := by
    funext x
    exact map_smul (actualRationalComponentExtraBranchGerm hStable x) t _

/-- One independent actual global defect section for every excess
branch at every actual original component intersection. -/
def actualRationalComponentExtraBranchGlobalSections :
    (Sigma (actualOverlapExtraBranches X) → K) →ₗ[K] ((F).presheaf.obj (op ⊤)) :=
  (defectGlobalGermEquiv hStable hFinite hClosed).symm.toLinearMap.comp
    (defectExtraBranchGerms hStable)

theorem actualRationalComponentExtraBranchGlobalSections_injective :
    Function.Injective (actualRationalComponentExtraBranchGlobalSections hStable hFinite hClosed) :=
  (defectGlobalGermEquiv hStable hFinite hClosed).symm.injective.comp (by
    intro a b h
    funext i
    rcases i with ⟨x,i⟩
    exact congr_fun (actualRationalComponentExtraBranchGerm_injective hStable x
      (congr_fun h x)) i)

end WP.AlgebraicGeometry.MarkedCurves
