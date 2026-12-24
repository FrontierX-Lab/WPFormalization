import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeDualModule
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! The canonical line giving the original ratio-one mark is the quotient of
the true ideal dual by its natural coefficient inclusion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance quotientOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev D := MarkedNodeIdeal u v →ₗ[A u v] A u v
private abbrev L := markedNodeDualLeft u v
private abbrev R := markedNodeDualRight u v
private abbrev p := originalMark u v

/-- The actual coefficient ring of the mark, viewed as a module over the original node. -/
def markedNodeCoefficientModule : ModuleCat (A u v) := by
  let : Module (A u v) B := Module.compHom B (p u v).toRingHom
  exact ModuleCat.of (A u v) B

/-- The canonical map from actual coefficients to the dual of the original ideal,
given by multiplying the inclusion of that ideal. -/
def markedNodeDualCoefficientInclusion : A u v →ₗ[A u v] D u v :=
  LinearMap.toSpanSingleton (A u v) (D u v) (MarkedNodeIdeal u v).subtype

private abbrev x := nodeQuotient u v (innerX B)
private abbrev y := nodeQuotient u v (outerY B)
private abbrev U := nodeQuotient u v (Polynomial.C (Polynomial.C u))
private abbrev V := nodeQuotient u v (Polynomial.C (Polynomial.C v))

private theorem xy_eq : x u v * y u v = U u v * V u v := by
  change Ideal.Quotient.mk (NodeTensor.equationIdeal B (u*v)) (innerX B) *
    Ideal.Quotient.mk _ (outerY B) = U u v * V u v
  rw [NodeTensor.coordinate_relation]
  exact map_mul (algebraMap B (A u v)) u v

private theorem left_values :
    L u v (firstMarkGenerator u v) = U u v ∧ L u v (secondMarkGenerator u v) = -y u v := by
  have h : ∃ F : D u v, F (firstMarkGenerator u v) = U u v ∧ F (secondMarkGenerator u v) = -y u v := by
    apply ExistsUnique.exists
    apply markedNodeIdealDual_exists_unique
    · change V u v * U u v + x u v * (-y u v) = 0
      linear_combination -(xy_eq u v)
    · change (y u v - V u v) * U u v - (x u v - U u v) * (-y u v) = 0
      linear_combination xy_eq u v
  exact Classical.choose_spec h

private theorem right_values :
    R u v (firstMarkGenerator u v) = x u v ∧ R u v (secondMarkGenerator u v) = -V u v := by
  have h : ∃ F : D u v, F (firstMarkGenerator u v) = x u v ∧ F (secondMarkGenerator u v) = -V u v := by
    apply ExistsUnique.exists
    apply markedNodeIdealDual_exists_unique
    · change V u v * x u v + x u v * (-V u v) = 0
      ring
    · change (y u v - V u v) * x u v - (x u v - U u v) * (-V u v) = 0
      linear_combination xy_eq u v
  exact Classical.choose_spec h

/-- The inclusion is the difference of the two actual incidence coordinate sections. -/
theorem markedNodeDualCoefficientInclusion_one :
    markedNodeDualCoefficientInclusion u v 1 = R u v - L u v := by
  rw [markedNodeDualCoefficientInclusion, LinearMap.toSpanSingleton_apply_one]
  apply markedNodeDual_ext u v
  · rw [LinearMap.sub_apply, (left_values u v).1, (right_values u v).1]
    rfl
  · rw [LinearMap.sub_apply, (left_values u v).2, (right_values u v).2]
    change y u v - V u v = -V u v - -y u v
    ring

private def dualGenerators : A u v × A u v →ₗ[A u v] D u v where
  toFun b := b.1 • R u v + b.2 • L u v
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' r a := by simp [smul_add, smul_smul, smul_eq_mul]

private theorem dualGenerators_surj : Function.Surjective (dualGenerators u v) := by
  intro F
  obtain ⟨r, s, h⟩ := markedNodeDual_generatorsSpan u v F
  exact ⟨⟨r, s⟩, h.symm⟩

private def markedCoefficient : A u v × A u v →ₗ[A u v] markedNodeCoefficientModule u v where
  toFun b := p u v (b.1 + b.2)
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r b := by
    change p u v (r * b.1 + r * b.2) = p u v r * p u v (b.1 + b.2)
    rw [← mul_add, map_mul]

private theorem markedCoefficient_kernel :
    LinearMap.ker (dualGenerators u v) ≤ LinearMap.ker (markedCoefficient u v) := by
  rintro ⟨r, s⟩ hs
  have h₀ : r • R u v + s • L u v = 0 := LinearMap.mem_ker.mp hs
  obtain ⟨a, b, hr, hs⟩ := markedNodeDual_relations_generate u v r s h₀
  change p u v (r + s) = 0
  change r = a * U u v + b * y u v at hr
  change s = -(a * x u v) - b * V u v at hs
  rw [hr, hs, map_add, map_add, map_mul, map_mul, map_sub, map_neg, map_mul, map_mul]
  have hu : p u v (U u v) = u := (p u v).commutes u
  have hv : p u v (V u v) = v := (p u v).commutes v
  have hx : p u v (x u v) = u := Polynomial.aevalAeval_X u v
  have hy : p u v (y u v) = v := Polynomial.aevalAeval_Y u v
  rw [hu, hv, hx, hy]
  ring

/-- The canonical marked line sends both actual homogeneous coordinates to one. -/
def markedNodeDualCanonicalLine : D u v →ₗ[A u v] markedNodeCoefficientModule u v :=
  (((dualGenerators u v).ker.liftQ (markedCoefficient u v) (markedCoefficient_kernel u v))).comp
    ((dualGenerators u v).quotKerEquivOfSurjective (dualGenerators_surj u v)).symm.toLinearMap

theorem markedNodeDualCanonicalLine_coordinates (r s : A u v) :
    markedNodeDualCanonicalLine u v (r • R u v + s • L u v) = p u v (r + s) := by
  change (dualGenerators u v).ker.liftQ (markedCoefficient u v) (markedCoefficient_kernel u v)
    (((dualGenerators u v).quotKerEquivOfSurjective (dualGenerators_surj u v)).symm
      (dualGenerators u v (r, s))) = _
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  rfl

theorem markedNodeDualCanonicalLine_surjective : Function.Surjective (markedNodeDualCanonicalLine u v) := by
  intro b
  let b' : B := b
  refine ⟨algebraMap B (A u v) b' • R u v + (0 : A u v) • L u v, ?_⟩
  exact (markedNodeDualCanonicalLine_coordinates u v (algebraMap B (A u v) b') 0).trans
    (by change p u v (algebraMap B (A u v) b' + 0) = b'; rw [add_zero]; exact (p u v).commutes b')

private theorem first_generator_smul_left :
    firstMarkEquation u v • L u v = U u v • (R u v - L u v) := by
  change (x u v - U u v) • L u v = _
  calc
    _ = x u v • L u v - U u v • L u v := sub_smul (x u v) (U u v) (L u v)
    _ = _ := by rw [markedNodeDual_x_left_eq_u_right u v, smul_sub]

private theorem second_generator_smul_left :
    secondMarkEquation u v • L u v = -y u v • (R u v - L u v) := by
  change (y u v - V u v) • L u v = _
  calc
    _ = y u v • L u v - V u v • L u v := sub_smul (y u v) (V u v) (L u v)
    _ = y u v • L u v - y u v • R u v := by rw [markedNodeDual_v_left_eq_y_right u v]
    _ = -(y u v • (R u v - L u v)) := by rw [smul_sub]; abel
    _ = _ := (neg_smul (y u v) (R u v - L u v)).symm

/-- The kernel of the actual marked line is precisely the image of the
canonical coefficient inclusion. -/
theorem markedNodeDualCanonicalLine_ker :
    (markedNodeDualCanonicalLine u v).ker = (markedNodeDualCoefficientInclusion u v).range := by
  apply le_antisymm
  · intro F hF
    obtain ⟨r, s, rfl⟩ := markedNodeDual_generatorsSpan u v F
    replace hF : markedNodeDualCanonicalLine u v (r • R u v + s • L u v) = 0 := LinearMap.mem_ker.mp hF
    rw [markedNodeDualCanonicalLine_coordinates] at hF
    have hMark : r + s ∈ RingHom.ker (p u v).toRingHom := hF
    rw [markIdeal_eq] at hMark
    obtain ⟨a, b, hPair⟩ := Ideal.mem_span_pair.mp hMark
    refine ⟨r + a * U u v - b * y u v, ?_⟩
    change (r + a * U u v - b * y u v) • (MarkedNodeIdeal u v).subtype =
      r • R u v + s • L u v
    have hIncl : (MarkedNodeIdeal u v).subtype = R u v - L u v := by
      simpa only [markedNodeDualCoefficientInclusion, LinearMap.toSpanSingleton_apply_one] using
        markedNodeDualCoefficientInclusion_one u v
    rw [hIncl]
    calc
      _ = r • (R u v - L u v) + a • (U u v • (R u v - L u v)) +
          b • ((-y u v) • (R u v - L u v)) := by
        rw [sub_eq_add_neg, add_smul, add_smul, smul_smul, smul_smul, mul_neg]
      _ = r • (R u v - L u v) + (a * firstMarkEquation u v + b * secondMarkEquation u v) • L u v := by
        rw [← first_generator_smul_left, ← second_generator_smul_left, smul_smul, smul_smul, add_smul]
        abel
      _ = _ := by rw [hPair, add_smul, smul_sub]; abel

  · rintro _ ⟨r, rfl⟩
    change markedNodeDualCanonicalLine u v (markedNodeDualCoefficientInclusion u v r) = 0
    have hCoeff : markedNodeDualCoefficientInclusion u v r = r • R u v + (-r) • L u v := by
      change r • (MarkedNodeIdeal u v).subtype = _
      have hIncl : (MarkedNodeIdeal u v).subtype = R u v - L u v := by
        simpa only [markedNodeDualCoefficientInclusion, LinearMap.toSpanSingleton_apply_one] using
          markedNodeDualCoefficientInclusion_one u v
      rw [hIncl, smul_sub, neg_smul r (L u v), sub_eq_add_neg]
    rw [hCoeff, markedNodeDualCanonicalLine_coordinates, add_neg_cancel, map_zero]

/-- The cokernel of the original ideal's coefficient inclusion is precisely
the original coefficient line at the mark. -/
def markedNodeDualCanonicalCokernel :
    ((D u v) ⧸ (markedNodeDualCoefficientInclusion u v).range) ≃ₗ[A u v] markedNodeCoefficientModule u v :=
  (Submodule.quotEquivOfEq _ _ (markedNodeDualCanonicalLine_ker u v).symm).trans
    ((markedNodeDualCanonicalLine u v).quotKerEquivOfSurjective (markedNodeDualCanonicalLine_surjective u v))

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
