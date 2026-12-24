import Papers.WP.Proof.AlgebraicGeometry.ActualRationalComponentDefect
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections

/-! Global functions on the disjoint union of the actual rational
components are precisely a separate ground-field constant on each component. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}
  {q : X ⟶ Spec (CommRingCat.of K)}
  {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}
  (hStable : RationalComponentStable q s)

local notation "I" => IrreducibleComponent X
local notation "F" => fun _ : I => projectiveLine K
local notation "Y" => rationalComponentCoproduct X K
local notation "p" => actualRationalComponentCoproductMap hStable ≫ q

private def lineConstantsEquiv :
    letI := GroundSections.groundAlgebra (lineStructureMorphism K)
    K ≃ₐ[K] Γ(projectiveLine K, ⊤) :=
  GroundSections.constantsEquiv _ (ProjectiveLineSections.constants_bijective K)

/-- Read all constants by restricting a genuine section along the
actual component inclusions of the coproduct. -/
def rationalComponentGlobalConstants :
    letI := GroundSections.groundAlgebra p
    Γ(Y, ⊤) →ₐ[K] (I → K) := by
  letI := GroundSections.groundAlgebra p
  letI := GroundSections.groundAlgebra (lineStructureMorphism K)
  let e := lineConstantsEquiv (K := K)
  refine {
    toRingHom := RingHom.pi fun i => e.symm.toRingHom.comp (Sigma.ι F i).appTop.hom
    commutes' := ?_ }
  intro c
  funext i
  change e.symm ((Sigma.ι F i).appTop (GroundSections.constants p c)) = c
  have h : Sigma.ι F i ≫ p = lineStructureMorphism K := by
    rw [← Category.assoc,actualRationalComponentCoproductMap_inclusion,
      actualRationalComponentMap_ground]
  have hRestrict : GroundSections.constants p ≫ (Sigma.ι F i).appTop =
      GroundSections.constants (lineStructureMorphism K) :=
    (GroundSections.constants_naturality (Sigma.ι F i) p).trans
      (congrArg GroundSections.constants h)
  change e.symm ((GroundSections.constants p ≫ (Sigma.ι F i).appTop) c) = c
  rw [hRestrict]
  exact e.symm_apply_apply c

private def componentConstantSection (b : I → K) : Γ(Y, ⊤) :=
  let φ : Y ⟶ Spec (CommRingCat.of (I → K)) :=
    Sigma.desc fun i => lineStructureMorphism K ≫
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : I => K) i))
  GroundSections.constants φ b

private theorem rationalComponentConstants_section (b : I → K) :
    letI := GroundSections.groundAlgebra p
    rationalComponentGlobalConstants hStable (componentConstantSection b) = b := by
  let := GroundSections.groundAlgebra p
  let := GroundSections.groundAlgebra (lineStructureMorphism K)
  let e := lineConstantsEquiv (K := K)
  let φ : Y ⟶ Spec (CommRingCat.of (I → K)) :=
    Sigma.desc fun i => lineStructureMorphism K ≫
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : I => K) i))
  funext i
  change e.symm ((GroundSections.constants φ ≫ (Sigma.ι F i).appTop) b) = b i
  rw [GroundSections.constants_naturality, Sigma.ι_comp_desc]
  have h : GroundSections.constants
        (lineStructureMorphism K ≫
          Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : I => K) i))) =
      CommRingCat.ofHom (Pi.evalRingHom (fun _ : I => K) i) ≫
        GroundSections.constants (lineStructureMorphism K) := by
    rw [GroundSections.constants, GroundSections.constants, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rw [h]
  exact e.symm_apply_apply (b i)

/-- Exact ground-linear equivalence, on the original structure sheaf. -/
def rationalComponentGlobalConstantsEquiv :
    letI := GroundSections.groundAlgebra p
    Γ(Y, ⊤) ≃ₐ[K] (I → K) := by
  letI := GroundSections.groundAlgebra p
  letI := GroundSections.groundAlgebra (lineStructureMorphism K)
  apply AlgEquiv.ofBijective (rationalComponentGlobalConstants hStable)
  constructor
  · intro x y h
    apply (sigmaOpenCover (fun _ : I => projectiveLine K)).ext_elem
    intro i
    exact (lineConstantsEquiv (K := K)).symm.injective (congr_fun h i)
  · intro b
    exact ⟨componentConstantSection b, rationalComponentConstants_section hStable b⟩

theorem rationalComponentGlobalSections_finrank [Finite I] :
    letI := GroundSections.groundAlgebra p
    Module.finrank K Γ(Y, ⊤) = Nat.card I := by
  let := GroundSections.groundAlgebra p
  let := Fintype.ofFinite I
  simpa [Module.finrank_pi, Nat.card_eq_fintype_card] using
    (rationalComponentGlobalConstantsEquiv hStable).toLinearEquiv.finrank_eq

end WP.AlgebraicGeometry.MarkedCurves
