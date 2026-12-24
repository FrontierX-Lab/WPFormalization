import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicMarkedIsoArbitraryBase
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Linear coordinates for a marked isomorphism on one actual
logarithmic power, retaining the full section-algebra action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
    {F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase H)

private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(F.prestable.curve, O A i ⊓ O A j) :=
  actualOpenFrameTransition (O A) A.frame i j
private abbrev C := actualAffineSectionRing F.prestable.projection (O A) (u A)
private abbrev U := actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A

/-- Global sections of the indicated power with the actual ground action. -/
abbrev actualStableLogarithmicPowerSections (d : ℕ) :=
  actualAffinePowerSections F.prestable.projection (O A) (u A) d

private def gradeEquiv (d : ℕ) : actualStableLogarithmicPowerSections A d ≃ₗ[R] U A d :=
  (LinearEquiv.ofInjective
    (actualAffineSectionRing_gradeInclusion F.prestable.projection (O A) (u A) d)
    (DirectSum.of_injective
      (β := fun n => (actualStableLogarithmicPowerSections A n : Type)) d)).trans
    (LinearEquiv.ofEq _ _ (actualAffineSectionRing_grade_eq_range
      F.prestable.projection (O A) (u A) d).symm)

variable (d : ℕ) (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
    H.prestable.marks F.prestable.marks)

section Coordinates
variable {S T M N : Type} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : Submodule R S} {Q : Submodule R T}
    (p : M ≃ₗ[R] P) (q : N ≃ₗ[R] Q)

private def restrictDegree (e : S ≃ₐ[R] T) (h : ∀ x, e x ∈ Q ↔ x ∈ P) :
    P ≃ₗ[R] Q := by
  refine e.toLinearEquiv.ofSubmodules _ _ ?_
  apply SetLike.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, hzx⟩
    exact (h x).mpr ((e.injective hzx) ▸ hz)
  · intro hy
    exact ⟨x, (h x).mp hy, rfl⟩

private def coordinateAction (e : S ≃ₐ[R] T) (h : ∀ x, e x ∈ Q ↔ x ∈ P) :
    M ≃ₗ[R] N :=
  p.trans ((restrictDegree e h).trans q.symm)

private theorem coordinateAgreement (e f : S ≃ₐ[R] T)
    (he : ∀ x, e x ∈ Q ↔ x ∈ P) (hf : ∀ x, f x ∈ Q ↔ x ∈ P)
    (h : coordinateAction p q e he = coordinateAction p q f hf)
    (x : S) (hx : x ∈ P) : e x = f x := by
  let y : P := ⟨x, hx⟩
  have H := DFunLike.congr_fun h (p.symm y)
  simp only [coordinateAction, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at H
  have h' : restrictDegree e he y = restrictDegree f hf y := q.symm.injective H
  exact congrArg (fun v : Q => v.val) h'

private theorem inverseMatrices {r s : ℕ} (u : Module.Basis (Fin r) R M)
    (v : Module.Basis (Fin s) R N) (e : M ≃ₗ[R] N) :
    let X := LinearMap.toMatrix u v e.toLinearMap
    ∃ Y : Matrix (Fin r) (Fin s) R, X * Y = 1 ∧ Y * X = 1 := by
  refine ⟨LinearMap.toMatrix v u e.symm.toLinearMap, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp v u v]
    have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => e.apply_symm_apply x
    rw [h, LinearMap.toMatrix_id]
  · rw [← LinearMap.toMatrix_comp u v u]
    have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => e.symm_apply_apply x
    rw [h, LinearMap.toMatrix_id]

end Coordinates

/-- The pullback of an actual marked arrow on global sections of a fixed power. -/
def actualStableMarkedPowerPullback :
    actualStableLogarithmicPowerSections A d ≃ₗ[R] actualStableLogarithmicPowerSections B d :=
  coordinateAction (gradeEquiv A d) (gradeEquiv B d)
    (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase a A B)
    (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade a A B d)

/-- Equality on the finite-power modules recovers the action on the
same homogeneous summand of the original section algebras. -/
theorem actualStableMarkedPowerPullback_agreement
    (b : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks)
    (h : actualStableMarkedPowerPullback A B d a = actualStableMarkedPowerPullback A B d b)
    (x : C A) (hx : x ∈ U A d) :
    actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase a A B x =
      actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase b A B x :=
  coordinateAgreement (gradeEquiv A d) (gradeEquiv B d)
    (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase a A B)
    (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase b A B)
    (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade a A B d)
    (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade b A B d) h x hx

variable {r s : ℕ}
    (p : Module.Basis (Fin r) R (actualStableLogarithmicPowerSections A d))
    (q : Module.Basis (Fin s) R (actualStableLogarithmicPowerSections B d))

/-- Matrix of the marked pullback in the two original power bases. -/
def actualStableMarkedPowerMatrix : Matrix (Fin s) (Fin r) R :=
  LinearMap.toMatrix p q (actualStableMarkedPowerPullback A B d a).toLinearMap

/-- Both matrix identities hold even before the two ranks have been identified. -/
theorem actualStableMarkedPowerMatrix_inverse :
    let X := actualStableMarkedPowerMatrix A B d a p q
    ∃ Y : Matrix (Fin r) (Fin s) R, X * Y = 1 ∧ Y * X = 1 :=
  inverseMatrices p q (actualStableMarkedPowerPullback A B d a)

end WP.AlgebraicGeometry.MarkedCurves
