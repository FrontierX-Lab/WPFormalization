import Papers.WP.Proof.AlgebraicGeometry.ActualNodeFundamentalDifferential
import Papers.WP.Proof.Geometry.Node.NodeBranchFiniteAlgebra
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Flat.Basic

/-! At the original split node the native adjunction line is the space of
branch forms with at most simple poles and opposite residues. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial KaehlerDifferential
open WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (K : Type) [Field K]

private abbrev A := NodeTensor.CoordinateRing K (0 : K)
private abbrev E := actualUniversalNodeNativeAdjunction K (0 : K)
private abbrev B := BranchProduct K

private def zeroChart : A K ≃ₐ[K] CoordinateRing K :=
  Ideal.quotientEquivAlgOfEq K (by simp [NodeTensor.equationIdeal, NodeTensor.equation, nodeIdeal])

private def branches : A K →ₐ[K] B K := (branchInclusion K).comp (zeroChart K).toAlgHom

private abbrev x : A K := Ideal.Quotient.mk (NodeTensor.equationIdeal K 0) (innerX K)
private abbrev y : A K := Ideal.Quotient.mk (NodeTensor.equationIdeal K 0) (outerY K)

private theorem branches_x : branches K (x K) = (X, 0) := by
  change branchInclusion K (xClass K) = _
  exact branchInclusion_x K

private theorem branches_y : branches K (y K) = (0, X) := by
  change branchInclusion K (yClass K) = _
  exact branchInclusion_y K

private theorem branches_compatible (a : A K) :
    (branches K a).1.coeff 0 = (branches K a).2.coeff 0 :=
  (mem_branchAlgebra K _).mp ((coordinateEquiv K (zeroChart K a)).property)

private theorem branches_range (p : B K) :
    (∃ a : A K, branches K a = p) ↔ p.1.coeff 0 = p.2.coeff 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact branches_compatible K a
  · intro hp
    let p' : branchAlgebra K := ⟨p, (mem_branchAlgebra K p).mpr hp⟩
    refine ⟨(zeroChart K).symm ((coordinateEquiv K).symm p'), ?_⟩
    change ((coordinateEquiv K) (zeroChart K
      ((zeroChart K).symm ((coordinateEquiv K).symm p')))).val = p
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- The actual origin action induced by either polynomial normalization branch. -/
def actualSplitNodeOrigin : A K →ₐ[K] K :=
  (atOrigin K).comp ((AlgHom.fst K K[X] K[X]).comp (branches K))

/-- Restrict the original Ext frame to the two branch coefficients for
(dX/X). The second coordinate carries the adjunction sign. -/
def actualSplitNodeAdjunctionBranchForms :
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    E K → B K := by
  letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  intro e
  let v := branches K ((actualUniversalNodeNativeAdjunctionFrame K 0).symm e)
  exact (v.1, -v.2)

/-- The adjunction line embeds into the product of its actual two branch forms. -/
theorem actualSplitNodeAdjunctionBranchForms_injective :
    Function.Injective (actualSplitNodeAdjunctionBranchForms K) := by
  intro a b h
  let e := actualUniversalNodeNativeAdjunctionFrame K (0 : K)
  apply e.symm.injective
  apply (zeroChart K).injective
  apply (branchInclusion_injective K)
  apply Prod.ext
  · have h₁ := congrArg (fun u : B K => u.1) h
    exact h₁
  · have h₂ := congrArg (fun u : B K => u.2) h
    exact neg_injective h₂

/-- The actual native Ext image consists precisely of branch forms
whose residues, computed as the constant coefficients of (dX/X), sum to zero. -/
theorem actualSplitNodeAdjunctionBranchForms_range (p : B K) :
    (∃ e : E K, actualSplitNodeAdjunctionBranchForms K e = p) ↔
      p.1.coeff 0 + p.2.coeff 0 = 0 := by
  let frame := actualUniversalNodeNativeAdjunctionFrame K (0 : K)
  constructor
  · rintro ⟨e, rfl⟩
    change (branches K (frame.symm e)).1.coeff 0 +
      (-(branches K (frame.symm e)).2).coeff 0 = 0
    rw [coeff_neg, branches_compatible K (frame.symm e), add_neg_cancel]
  · intro hp
    have h : (p.1, -p.2).1.coeff 0 = (p.1, -p.2).2.coeff 0 := by
      change p.1.coeff 0 = (-p.2).coeff 0
      rw [coeff_neg]
      exact eq_neg_of_add_eq_zero_left hp
    obtain ⟨a, ha⟩ := (branches_range K (p.1, -p.2)).mpr h
    refine ⟨frame a, ?_⟩
    change ((branches K (frame.symm (frame a))).1, -(branches K (frame.symm (frame a))).2) = p
    rw [LinearEquiv.symm_apply_apply, ha]
    exact Prod.ext rfl (neg_neg p.2)

/-- The residue equation is onto the actual residue field at the original node. -/
theorem actualSplitNodeBranchResidueSum_surjective :
    Function.Surjective (fun p : B K => p.1.coeff 0 + p.2.coeff 0) := by
  intro r
  exact ⟨(C r, 0), by simp⟩

/-- The two genuine Kähler coordinate forms are regular on their surviving
branches, with the coordinate (X) in the original simple-pole frame. -/
theorem actualSplitNodeAdjunctionBranchForms_coordinates :
    actualSplitNodeAdjunctionBranchForms K
        (actualNodeFundamentalDifferential K 0 (D K (A K) (x K))) = (X, 0) ∧
      actualSplitNodeAdjunctionBranchForms K
        (actualNodeFundamentalDifferential K 0 (D K (A K) (y K))) = (0, X) := by
  let frame := actualUniversalNodeNativeAdjunctionFrame K (0 : K)
  constructor
  · rw [actualNodeFundamentalDifferential_D_X]
    change ((branches K (frame.symm (frame (x K)))).1,
      -(branches K (frame.symm (frame (x K)))).2) = _
    rw [LinearEquiv.symm_apply_apply, branches_x]
    simp
  · rw [actualNodeFundamentalDifferential_D_Y]
    change ((branches K (frame.symm (frame (-y K)))).1,
      -(branches K (frame.symm (frame (-y K)))).2) = _
    rw [LinearEquiv.symm_apply_apply, map_neg, branches_y]
    simp

/-- The branch coefficients of the original Ext frame have residues (1)
and (-1). Each pole therefore contributes exactly one to its branch. -/
theorem actualSplitNodeAdjunctionBranchForms_generator :
    actualSplitNodeAdjunctionBranchForms K (actualUniversalNodeNativeAdjunctionFrame K 0 1) =
      (1, -1) := by
  let frame := actualUniversalNodeNativeAdjunctionFrame K (0 : K)
  change ((branches K (frame.symm (frame 1))).1, -(branches K (frame.symm (frame 1))).2) = _
  rw [LinearEquiv.symm_apply_apply, map_one]
  rfl

local instance branchAlgebraAction : Algebra (A K) (B K) := (branches K).toRingHom.toAlgebra

local instance (priority := 3000) branchModule : Module (A K) (B K) :=
  (branchAlgebraAction K).toModule

local instance (priority := 3000) branchSMul : SMul (A K) (B K) :=
  (branchAlgebraAction K).toSMul

local instance originModule : Module (A K) K :=
  Module.compHom K (actualSplitNodeOrigin K).toRingHom

private theorem branch_smul (a : A K) (p : B K) : a • p = branches K a * p :=
  @Algebra.smul_def (A K) (B K) _ _ (branchAlgebraAction K) a p

private theorem origin_smul (a : A K) (p : K) : a • p = (branches K a).1.coeff 0 * p := rfl

/-- The restriction of the original native Ext line is linear over the
actual original node ring acting on its two branches. -/
def actualSplitNodeAdjunctionBranchFormsLinear :
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    E K →ₗ[A K] B K := by
  letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  let e := actualUniversalNodeNativeAdjunctionFrame K (0 : K)
  refine ⟨⟨actualSplitNodeAdjunctionBranchForms K, ?_⟩, ?_⟩
  · intro a b
    change ((branches K (e.symm (a + b))).1, -(branches K (e.symm (a + b))).2) =
      ((branches K (e.symm a)).1, -(branches K (e.symm a)).2) +
        ((branches K (e.symm b)).1, -(branches K (e.symm b)).2)
    rw [map_add, map_add]
    exact Prod.ext rfl (neg_add _ _)
  · intro a b
    change ((branches K (e.symm (a • b))).1, -(branches K (e.symm (a • b))).2) =
      a • ((branches K (e.symm b)).1, -(branches K (e.symm b)).2)
    rw [branch_smul]
    change ((branches K (e.symm (a • b))).1, -(branches K (e.symm (a • b))).2) =
      branches K a * ((branches K (e.symm b)).1, -(branches K (e.symm b)).2)
    rw [map_smul]
    change ((branches K (a * e.symm b)).1, -(branches K (a * e.symm b)).2) = _
    rw [map_mul]
    exact Prod.ext rfl (mul_neg _ _).symm

/-- The two actual residues sum in the residue field of the original node,
with the module action through the original origin. -/
def actualSplitNodeBranchResidueSum : B K →ₗ[A K] K := by
  refine ⟨⟨fun p => p.1.coeff 0 + p.2.coeff 0, ?_⟩, ?_⟩
  · intro p q
    change (p.1 + q.1).coeff 0 + (p.2 + q.2).coeff 0 =
      (p.1.coeff 0 + p.2.coeff 0) + (q.1.coeff 0 + q.2.coeff 0)
    simp only [coeff_add]
    ac_rfl
  · intro a p
    change (a • p).1.coeff 0 + (a • p).2.coeff 0 = a • (p.1.coeff 0 + p.2.coeff 0)
    rw [branch_smul, origin_smul]
    change ((branches K a).1 * p.1).coeff 0 + ((branches K a).2 * p.2).coeff 0 =
      (branches K a).1.coeff 0 * (p.1.coeff 0 + p.2.coeff 0)
    change atOrigin K ((branches K a).1 * p.1) + atOrigin K ((branches K a).2 * p.2) =
      atOrigin K (branches K a).1 * (atOrigin K p.1 + atOrigin K p.2)
    rw [map_mul, map_mul, show atOrigin K (branches K a).2 = atOrigin K (branches K a).1
      from (branches_compatible K a).symm, mul_add]

/-- The local normalization-residue sequence of the actual split node is
short exact on the original adjunction coefficient module. -/
theorem actualSplitNodeAdjunctionBranchResidue_shortExact :
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    Function.Injective (actualSplitNodeAdjunctionBranchFormsLinear K) ∧
      Function.Exact (actualSplitNodeAdjunctionBranchFormsLinear K)
        (actualSplitNodeBranchResidueSum K) ∧
      Function.Surjective (actualSplitNodeBranchResidueSum K) := by
  let := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  exact ⟨actualSplitNodeAdjunctionBranchForms_injective K,
    fun p => (actualSplitNodeAdjunctionBranchForms_range K p).symm,
    actualSplitNodeBranchResidueSum_surjective K⟩

/-- The genuine branch-residue sequence pulls back exactly on every flat
algebra over the original node, in particular on its étale charts. -/
theorem actualSplitNodeAdjunctionBranchResidue_flatBaseChange_shortExact
    (S : Type) [CommRing S] [Algebra (A K) S] [Module.Flat (A K) S] :
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    Function.Injective ((actualSplitNodeAdjunctionBranchFormsLinear K).lTensor S) ∧
      Function.Exact ((actualSplitNodeAdjunctionBranchFormsLinear K).lTensor S)
        ((actualSplitNodeBranchResidueSum K).lTensor S) ∧
      Function.Surjective ((actualSplitNodeBranchResidueSum K).lTensor S) := by
  let := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  obtain ⟨hi, he, hs⟩ := actualSplitNodeAdjunctionBranchResidue_shortExact K
  exact ⟨Module.Flat.lTensor_preserves_injective_linearMap _ hi, Module.Flat.lTensor_exact S he,
    LinearMap.lTensor_surjective S hs⟩

end WP.AlgebraicGeometry.UniversalSmoothing
