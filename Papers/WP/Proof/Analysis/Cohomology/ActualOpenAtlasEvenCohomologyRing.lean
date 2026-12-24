import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasCohomologyWedge
import Mathlib.Algebra.DirectSum.Algebra

/-! The direct sum of the actual even real cohomology groups has the product
induced by wedge and the unit represented by the constant function. -/

noncomputable section
set_option autoImplicit false

open scoped DirectSum

namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

variable {ι A : Type} {d : ℕ} (C : OpenSmoothChartArrows ι A (Fin d → ℝ))

/-- The component in internal degree `n` computes real cohomology in degree `2 * n`. -/
abbrev evenClass (n : ℕ) := C.closedFormQuotient (2 * n)

private def quotientCast {p q : ℕ} (h : p = q) :
    C.closedFormQuotient p ≃ₗ[ℝ] C.closedFormQuotient q := by
  subst q
  exact LinearEquiv.refl ℝ _

private theorem quotientCast_apply {p q : ℕ} (h : p = q) (a : C.closedFormQuotient p) :
    C.quotientCast h a = (h ▸ a : C.closedFormQuotient q) := by
  subst q
  rfl

private def evenProduct (p q : ℕ) :
    C.evenClass p →ₗ[ℝ] C.evenClass q →ₗ[ℝ] C.evenClass (p + q) :=
  (C.quotientWedge (2 * p) (2 * q)).compr₂ₛₗ
    (C.quotientCast (Nat.mul_add 2 p q).symm).toLinearMap

private def evenUnit : C.evenClass 0 := C.quotientWedgeUnit

private def fullGrading : GradedMonoid C.evenClass → GradedMonoid C.closedFormQuotient
  | ⟨n, a⟩ => ⟨2 * n, a⟩

private theorem fullGrading_injective : Function.Injective C.fullGrading := by
  rintro ⟨p, a⟩ ⟨q, b⟩ h
  have hDegree : p = q := by
    have hEven := congrArg Sigma.fst h
    change 2 * p = 2 * q at hEven
    omega
  subst q
  cases h
  rfl

private def fullProduct (a b : GradedMonoid C.closedFormQuotient) :
    GradedMonoid C.closedFormQuotient := ⟨a.1 + b.1, C.quotientWedge a.1 b.1 a.2 b.2⟩

private theorem fullGrading_evenProduct {p q : ℕ} (a : C.evenClass p) (b : C.evenClass q) :
    C.fullGrading ⟨p + q, C.evenProduct p q a b⟩ =
      C.fullProduct (C.fullGrading ⟨p, a⟩) (C.fullGrading ⟨q, b⟩) := by
  change GradedMonoid.mk (2 * (p + q))
      (C.quotientCast (Nat.mul_add 2 p q).symm (C.quotientWedge (2 * p) (2 * q) a b)) = _
  rw [C.quotientCast_apply]
  exact Sigma.ext (Nat.mul_add 2 p q) (eqRec_heq _ _)

private theorem fullProduct_assoc (a b c : GradedMonoid C.closedFormQuotient) :
    C.fullProduct (C.fullProduct a b) c = C.fullProduct a (C.fullProduct b c) := by
  rcases a with ⟨p, a⟩
  rcases b with ⟨q, b⟩
  rcases c with ⟨r, c⟩
  apply Sigma.ext (Nat.add_assoc p q r)
  exact (eqRec_heq (Nat.add_assoc p q r) _).symm.trans (heq_of_eq (C.quotientWedge_assoc a b c))

private theorem evenProduct_assoc {p q r : ℕ}
    (a : C.evenClass p) (b : C.evenClass q) (c : C.evenClass r) :
    (⟨(p + q) + r, C.evenProduct (p + q) r (C.evenProduct p q a b) c⟩ :
      GradedMonoid C.evenClass) =
      ⟨p + (q + r), C.evenProduct p (q + r) a (C.evenProduct q r b c)⟩ := by
  apply C.fullGrading_injective
  simp only [C.fullGrading_evenProduct]
  exact C.fullProduct_assoc _ _ _

private theorem evenProduct_comm {p q : ℕ} (a : C.evenClass p) (b : C.evenClass q) :
    (⟨p + q, C.evenProduct p q a b⟩ : GradedMonoid C.evenClass) =
      ⟨q + p, C.evenProduct q p b a⟩ := by
  apply C.fullGrading_injective
  simp only [C.fullGrading_evenProduct]
  apply Sigma.ext (Nat.add_comm (2 * p) (2 * q))
  exact (eqRec_heq (Nat.add_comm (2 * p) (2 * q)) _).symm.trans
    (heq_of_eq (C.quotientWedge_even_comm a b))

private theorem evenProduct_unit {p : ℕ} (a : C.evenClass p) :
    C.evenProduct p 0 a C.evenUnit = a := by
  change C.quotientCast (Nat.mul_add 2 p 0).symm
    (C.quotientWedge (2 * p) 0 a C.quotientWedgeUnit) = a
  rw [C.quotientWedgeUnit_right]
  rfl

section EvenGradedRing

local instance evenClassGOne : GradedMonoid.GOne C.evenClass where
  one := C.evenUnit

local instance evenClassGMul : GradedMonoid.GMul C.evenClass where
  mul := fun {p q} a b => C.evenProduct p q a b

local instance evenClassGNonUnitalNonAssocSemiring :
    DirectSum.GNonUnitalNonAssocSemiring C.evenClass where
  mul_zero := fun {p q} a => (C.evenProduct p q a).map_zero
  zero_mul := fun {p q} b =>
    congrArg (fun f : C.evenClass q →ₗ[ℝ] C.evenClass (p + q) => f b)
      (C.evenProduct p q).map_zero
  mul_add := fun {p q} a b c => (C.evenProduct p q a).map_add b c
  add_mul := fun {p q} a b c =>
    congrArg (fun f : C.evenClass q →ₗ[ℝ] C.evenClass (p + q) => f c)
      ((C.evenProduct p q).map_add a b)

local instance evenClassGMonoid : GradedMonoid.GMonoid C.evenClass where
  one_mul := fun ⟨p, a⟩ =>
    (C.evenProduct_comm (p := 0) (q := p) C.evenUnit a).trans
      (congrArg (fun v : C.evenClass p => (⟨p, v⟩ : GradedMonoid C.evenClass))
        (C.evenProduct_unit a))
  mul_one := fun ⟨p, a⟩ =>
    congrArg (fun v : C.evenClass p => (⟨p, v⟩ : GradedMonoid C.evenClass))
      (C.evenProduct_unit a)
  mul_assoc := fun ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩ =>
    C.evenProduct_assoc (p := p) (q := q) (r := r) a b c

local instance evenClassGCommMonoid : GradedMonoid.GCommMonoid C.evenClass where
  mul_comm := fun ⟨p, a⟩ ⟨q, b⟩ => C.evenProduct_comm (p := p) (q := q) a b

local instance evenClassGSemiring : DirectSum.GSemiring C.evenClass where
  natCast := fun n => n • C.evenUnit
  natCast_zero := zero_nsmul _
  natCast_succ := fun n => succ_nsmul C.evenUnit n

local instance evenClassGCommSemiring : DirectSum.GCommSemiring C.evenClass where

local instance evenClassGRing : DirectSum.GRing C.evenClass where
  intCast := fun z => z • C.evenUnit
  intCast_ofNat := fun n => natCast_zsmul C.evenUnit n
  intCast_negSucc_ofNat := fun n => negSucc_zsmul C.evenUnit n

instance evenClassGCommRing : DirectSum.GCommRing C.evenClass where

private theorem evenProduct_smul_unit {p : ℕ} (a : C.evenClass p) (r : ℝ) :
    C.evenProduct p 0 a (r • C.evenUnit) = r • a := by
  rw [(C.evenProduct p 0 a).map_smul, C.evenProduct_unit a]

instance evenClassGAlgebra : DirectSum.GAlgebra ℝ C.evenClass where
  toFun := (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) C.evenUnit).toAddMonoidHom
  map_one := by
    change (1 : ℝ) • C.evenUnit = C.evenUnit
    exact one_smul ℝ C.evenUnit
  map_mul r s := by
    change GradedMonoid.mk 0 ((r * s) • C.evenUnit) =
      GradedMonoid.mk 0 (C.evenProduct 0 0 (r • C.evenUnit) (s • C.evenUnit))
    rw [C.evenProduct_smul_unit, smul_smul, mul_comm s r]
  commutes r := fun ⟨p, a⟩ => C.evenProduct_comm (p := 0) (q := p) (r • C.evenUnit) a
  smul_def r := fun ⟨p, a⟩ =>
    ((C.evenProduct_comm (p := 0) (q := p) (r • C.evenUnit) a).trans
      (congrArg (fun v : C.evenClass p => (⟨p, v⟩ : GradedMonoid C.evenClass))
        (C.evenProduct_smul_unit a r))).symm

/-- The real algebra underlying the direct sum of the even cohomology of the open atlas. -/
abbrev evenCohomologyRing := ⨁ n : ℕ, C.evenClass n

instance evenCohomologyCommRing : CommRing C.evenCohomologyRing :=
  DirectSum.commRing C.evenClass

set_option synthInstance.maxHeartbeats 100000 in
-- The lifted real action unfolds the closed-form quotient in each summand.
instance evenCohomologyAlgebra : Algebra ℝ C.evenCohomologyRing := by
  change Algebra ℝ (⨁ n : ℕ, C.evenClass n)
  infer_instance

/-- Add a closed real form to the summand in its geometric cohomological degree. -/
def evenCohomologyClass (n : ℕ) (ω : C.closedForms (2 * n)) : C.evenCohomologyRing :=
  DirectSum.of C.evenClass n ((C.exactForms (2 * n)).mkQ ω)

/-- The graded summand is the actual homology object of the chart de Rham complex. -/
def evenClassCohomologyEquiv (n : ℕ) : C.evenClass n ≃ₗ[ℝ] C.cohomology (2 * n) :=
  (C.cohomologyQuotientEquiv (2 * n)).symm

end EvenGradedRing

end WP.Geometry.Cohomology.OpenSmoothChartArrows
