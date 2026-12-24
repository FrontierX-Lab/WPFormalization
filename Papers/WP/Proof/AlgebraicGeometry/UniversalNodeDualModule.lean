import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedIdealDual
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeDualGenerators

/-! The canonical two-generator presentation of the actual dual of the nodal section ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance dualOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private def x : A u v := nodeQuotient u v (innerX B)
private def y : A u v := nodeQuotient u v (outerY B)
private def U : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C u))
private def V : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C v))

private theorem xy_eq : x u v * y u v = U u v * V u v := by
  change Ideal.Quotient.mk (NodeTensor.equationIdeal B (u*v)) (innerX B) *
    Ideal.Quotient.mk _ (outerY B) = U u v * V u v
  rw [NodeTensor.coordinate_relation]
  exact map_mul (algebraMap B (OriginalRing u v)) u v

private theorem leftDual_exists :
    ∃ F : MarkedNodeIdeal u v →ₗ[A u v] A u v,
      F (firstMarkGenerator u v) = U u v ∧ F (secondMarkGenerator u v) = -y u v := by
  apply ExistsUnique.exists
  apply markedNodeIdealDual_exists_unique
  · change V u v * U u v + x u v * (-y u v) = 0
    linear_combination -(xy_eq u v)
  · change (y u v - V u v)*U u v - (x u v - U u v)*(-y u v) = 0
    linear_combination xy_eq u v

private theorem rightDual_exists :
    ∃ F : MarkedNodeIdeal u v →ₗ[A u v] A u v,
      F (firstMarkGenerator u v) = x u v ∧ F (secondMarkGenerator u v) = -V u v := by
  apply ExistsUnique.exists
  apply markedNodeIdealDual_exists_unique
  · change V u v * x u v + x u v * (-V u v) = 0
    ring
  · change (y u v - V u v)*x u v - (x u v - U u v)*(-V u v) = 0
    linear_combination xy_eq u v

/-- The actual ideal dual section with coordinate values `u, −y`. -/
def markedNodeDualLeft : MarkedNodeIdeal u v →ₗ[A u v] A u v :=
  Classical.choose (leftDual_exists u v)

/-- The actual ideal dual section with coordinate values `x, −v`. -/
def markedNodeDualRight : MarkedNodeIdeal u v →ₗ[A u v] A u v :=
  Classical.choose (rightDual_exists u v)

@[simp] private theorem left_first : markedNodeDualLeft u v (firstMarkGenerator u v) = U u v :=
  (Classical.choose_spec (leftDual_exists u v)).1

@[simp] private theorem left_second : markedNodeDualLeft u v (secondMarkGenerator u v) = -y u v :=
  (Classical.choose_spec (leftDual_exists u v)).2

@[simp] private theorem right_first : markedNodeDualRight u v (firstMarkGenerator u v) = x u v :=
  (Classical.choose_spec (rightDual_exists u v)).1

@[simp] private theorem right_second : markedNodeDualRight u v (secondMarkGenerator u v) = -V u v :=
  (Classical.choose_spec (rightDual_exists u v)).2

private theorem markedNodeDual_values_relations (F : MarkedNodeIdeal u v →ₗ[A u v] A u v) :
    V u v * F (firstMarkGenerator u v) + x u v * F (secondMarkGenerator u v) = 0 ∧
      secondMarkEquation u v * F (firstMarkGenerator u v) -
        firstMarkEquation u v * F (secondMarkGenerator u v) = 0 := by
  have hRel₁ : V u v • firstMarkGenerator u v + x u v • secondMarkGenerator u v = 0 :=
    Subtype.ext (markEquation_relation_x u v)
  have hRel₂ : secondMarkEquation u v • firstMarkGenerator u v -
      firstMarkEquation u v • secondMarkGenerator u v = 0 := by
    apply Subtype.ext
    change secondMarkEquation u v * firstMarkEquation u v -
      firstMarkEquation u v * secondMarkEquation u v = 0
    ring
  exact ⟨by simpa only [map_add,map_smul,map_zero,smul_eq_mul] using congrArg F hRel₁,
    by simpa only [map_sub,map_smul,map_zero,smul_eq_mul] using congrArg F hRel₂⟩

/-- An actual dual section is determined by its values on the two mark equations. -/
theorem markedNodeDual_ext (F G : MarkedNodeIdeal u v →ₗ[A u v] A u v)
    (hx : F (firstMarkGenerator u v) = G (firstMarkGenerator u v))
    (hy : F (secondMarkGenerator u v) = G (secondMarkGenerator u v)) : F = G := by
  obtain ⟨h₁,h₂⟩ := markedNodeDual_values_relations u v F
  exact (markedNodeIdealDual_exists_unique u v _ _ h₁ h₂).unique ⟨rfl,rfl⟩ ⟨hx.symm,hy.symm⟩

/-- The first projective incidence equation is an actual relation of dual sections. -/
theorem markedNodeDual_x_left_eq_u_right :
    nodeQuotient u v (innerX B) • markedNodeDualLeft u v =
      nodeQuotient u v (Polynomial.C (Polynomial.C u)) • markedNodeDualRight u v := by
  apply markedNodeDual_ext u v
  · change x u v * markedNodeDualLeft u v (firstMarkGenerator u v) =
      U u v * markedNodeDualRight u v (firstMarkGenerator u v)
    rw [left_first,right_first]
    ring
  · change x u v * markedNodeDualLeft u v (secondMarkGenerator u v) =
      U u v * markedNodeDualRight u v (secondMarkGenerator u v)
    rw [left_second,right_second,mul_neg,mul_neg,xy_eq]

/-- The second projective incidence equation is an actual relation of dual sections. -/
theorem markedNodeDual_v_left_eq_y_right :
    nodeQuotient u v (Polynomial.C (Polynomial.C v)) • markedNodeDualLeft u v =
      nodeQuotient u v (outerY B) • markedNodeDualRight u v := by
  apply markedNodeDual_ext u v
  · change V u v * markedNodeDualLeft u v (firstMarkGenerator u v) =
      y u v * markedNodeDualRight u v (firstMarkGenerator u v)
    rw [left_first,right_first,mul_comm (y u v),xy_eq]
    ring
  · change V u v * markedNodeDualLeft u v (secondMarkGenerator u v) =
      y u v * markedNodeDualRight u v (secondMarkGenerator u v)
    rw [left_second,right_second]
    ring

/-- Every actual linear dual section is generated by the two literal coordinate sections. -/
theorem markedNodeDual_generatorsSpan (F : MarkedNodeIdeal u v →ₗ[A u v] A u v) :
    ∃ r s : A u v, F = r • markedNodeDualRight u v + s • markedNodeDualLeft u v := by
  let a := F (firstMarkGenerator u v)
  let b := F (secondMarkGenerator u v)
  obtain ⟨h₁,h₂⟩ := markedNodeDual_values_relations u v F
  obtain ⟨r,s,ha,hb⟩ := markedNodeDualCoordinates_generate u v a b h₁ h₂
  refine ⟨r,s,?_⟩
  apply (markedNodeIdealDual_exists_unique u v a b h₁ h₂).unique
  · exact ⟨rfl,rfl⟩
  · constructor
    · change r * markedNodeDualRight u v (firstMarkGenerator u v) +
        s * markedNodeDualLeft u v (firstMarkGenerator u v) = a
      rw [right_first, left_first]
      exact ha.symm
    · change r * markedNodeDualRight u v (secondMarkGenerator u v) +
        s * markedNodeDualLeft u v (secondMarkGenerator u v) = b
      rw [right_second,left_second,hb]
      change r * (-V u v) + s * (-y u v) = -(r * V u v) - s * y u v
      ring

/-- The two projective incidence equations generate the relations between the
actual ideal-dual sections. -/
theorem markedNodeDual_relations_generate (r s : A u v)
    (h : r • markedNodeDualRight u v + s • markedNodeDualLeft u v = 0) :
    ∃ a b : A u v, r = a*U u v+b*y u v ∧ s = -(a*x u v)-b*V u v := by
  have hx := congrArg (fun F : MarkedNodeIdeal u v →ₗ[A u v] A u v =>
    F (firstMarkGenerator u v)) h
  have hy := congrArg (fun F : MarkedNodeIdeal u v →ₗ[A u v] A u v =>
    F (secondMarkGenerator u v)) h
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,
    right_first,left_first,right_second,left_second,smul_eq_mul] at hx hy
  let hEq := congrArg (NodeTensor.equationIdeal B) (mul_comm u v)
  let e : A u v ≃ₐ[B] A v u := Ideal.quotientEquivAlgOfEq B hEq
  have he (p : B[X][Y]) : e (nodeQuotient u v p) = nodeQuotient v u p :=
    Ideal.quotientEquivAlgOfEq_mk B hEq p
  have hr : V v u * e s + x v u * e r = 0 := by
    have H : U u v*s+x u v*r = 0 := by linear_combination hx
    simpa only [map_add,map_mul,map_zero,U,V,x,he] using congrArg e H
  have hs : y v u * e s + U v u * e r = 0 := by
    have H : y u v*s+V u v*r = 0 := by linear_combination -hy
    simpa only [map_add,map_mul,map_zero,U,V,y,he] using congrArg e H
  have h₂ : secondMarkEquation v u * e s - firstMarkEquation v u * e r = 0 := by
    change (y v u - V v u) * e s - (x v u - U v u) * e r = 0
    linear_combination hs-hr
  obtain ⟨p,q,hS,hR⟩ := markedNodeDualCoordinates_generate v u (e s) (e r) hr h₂
  have hS' : e s = p*x v u+q*U v u := hS
  have hR' : e r = -(p*V v u)-q*y v u := hR
  refine ⟨-(e.symm p),-(e.symm q),e.injective ?_,e.injective ?_⟩
  · rw [hR',map_add,map_mul,map_mul,map_neg,map_neg,e.apply_symm_apply,e.apply_symm_apply]
    simp only [U,V,y,he]
    ring
  · rw [hS',map_sub,map_neg,map_mul,map_mul,map_neg,map_neg,e.apply_symm_apply,e.apply_symm_apply]
    simp only [x,U,V,he]
    ring

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
