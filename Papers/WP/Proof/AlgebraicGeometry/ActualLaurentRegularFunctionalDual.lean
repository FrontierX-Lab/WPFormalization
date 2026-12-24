import Papers.WP.Proof.AlgebraicGeometry.ActualFreeLaurentCechDualLattices
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedNativeH1Dual

/-! The genuine regular Laurent-linear functionals themselves,
with the original scalar action, compute the native first-cohomology
dual of a framed line on a finite flat source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Finsupp LaurentPolynomial
open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry

section Coefficients

variable {R J : Type} [CommRing R] [Finite J]

local notation "L" => LaurentPolynomial R
local notation "E" => (J →₀ L)
local notation "A" => (J × ℤ →₀ R)

/-- The genuine coefficient vector and its actual Laurent-linear
evaluation are equivalent as modules over the original ground. -/
def actualFreeLaurentFunctionalEquiv : A ≃ₗ[R] (E →ₗ[L] L) :=
  LinearEquiv.ofBijective
    { toFun := actualFreeLaurentFunctional
      map_add' := by
        intro a b
        apply Finsupp.lhom_ext
        intro i x
        simp only [actualFreeLaurentFunctional_single, map_add, Finsupp.add_apply,
          LinearMap.add_apply, add_mul]
      map_smul' := by
        intro r a
        apply Finsupp.lhom_ext
        intro i x
        simp only [actualFreeLaurentFunctional_single, map_smul, Finsupp.smul_apply,
          LinearMap.smul_apply, smul_mul_assoc, RingHom.id_apply] }
    ⟨actualFreeLaurentFunctional_injective, actualFreeLaurentFunctional_surjective⟩

/-- The actual module of genuine Laurent-linear functionals regular
on both original charts with their ordered line differentials. -/
def actualFreeLaurentRegularFunctionalSubmodule (g : E ≃ₗ[L] E) :
    Submodule R (E →ₗ[L] L) :=
  (actualLaurentCechResidueAnnihilator (actualFreeLaurentTransitionInCoefficients g)).map
    actualFreeLaurentFunctionalEquiv.toLinearMap

/-- The submodule membership predicate is precisely the original
two regularity tests on genuine Laurent-linear functionals. -/
theorem mem_actualFreeLaurentRegularFunctionalSubmodule (g : E ≃ₗ[L] E) (ℓ : E →ₗ[L] L) :
    ℓ ∈ actualFreeLaurentRegularFunctionalSubmodule g ↔
      ActualFreeLaurentFunctional_regular g ℓ := by
  change (∃ x, x ∈ actualLaurentCechResidueAnnihilator
      (actualFreeLaurentTransitionInCoefficients g) ∧ actualFreeLaurentFunctional x = ℓ) ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (actualFreeLaurentResidueAnnihilator_iff_dualLattices g x).mp hx
  · intro hℓ
    obtain ⟨x, rfl⟩ := actualFreeLaurentFunctional_surjective ℓ
    exact ⟨x, (actualFreeLaurentResidueAnnihilator_iff_dualLattices g x).mpr hℓ, rfl⟩

/-- The exact residue-annihilator module is the actual regular
functional module over the same ground. -/
def actualFreeLaurentResidueAnnihilator_regularEquiv (g : E ≃ₗ[L] E) :
    actualLaurentCechResidueAnnihilator (actualFreeLaurentTransitionInCoefficients g)
      ≃ₗ[R] actualFreeLaurentRegularFunctionalSubmodule g :=
  actualFreeLaurentFunctionalEquiv.ofSubmodules _ _ rfl

end Coefficients

namespace ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K)

/-- Genuine regular Laurent-linear functionals give the native first
cohomology dual on the original finite flat source with its actual line. -/
theorem actualFiniteFlatProjectiveLine_framedModule_nativeH1RegularFunctionalDual
    [IsFinite f] [Flat f] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (A : ι → X.Opens)
    (F : ∀ i, M.over (A i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (A i)))
    (hA : iSup A = ⊤) :
    ∃ (n : ℕ) (g : (Fin n →₀ LaurentPolynomial K) ≃ₗ[LaurentPolynomial K]
        (Fin n →₀ LaurentPolynomial K)),
      Nonempty (actualFreeLaurentRegularFunctionalSubmodule g ≃ₗ[K]
        (actualNativeAffineModuleCohomology (f ≫ lineStructureMorphism K) M 1 →ₗ[K] K)) := by
  obtain ⟨n, g, ⟨e⟩⟩ := actualFiniteFlatProjectiveLine_framedModule_nativeH1ResidueDual f M A F hA
  exact ⟨n, g, ⟨(actualFreeLaurentResidueAnnihilator_regularEquiv g).symm.trans e⟩⟩

end ProjectiveH1
end WP.AlgebraicGeometry
