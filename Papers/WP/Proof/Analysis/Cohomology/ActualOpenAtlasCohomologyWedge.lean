import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasClosedWedge
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasClassQuotient
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! The actual wedge descends from compatible closed forms modulo the image
of the exterior differential in the same open-atlas complex. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

variable {ι A : Type} {d : ℕ} (C : OpenSmoothChartArrows ι A (Fin d → ℝ))

/-- The concrete closed-form quotient computing the cohomology of this complex. -/
abbrev closedFormQuotient (n : ℕ) := C.closedForms n ⧸ C.exactForms n

private theorem mem_boundaries_of_val_eq {m n : ℕ} (e : m = n + 1) (z : C.closedForms m)
    (α : C.forms n) (h : (e ▸ z.val : C.forms (n + 1)) = C.differential n α) :
    z ∈ C.exactForms m := by
  subst m
  rw [C.exactForms_succ]
  exact ⟨α, Subtype.ext h.symm⟩

private theorem closedWedge_mem_boundaries_left {p q : ℕ} (α : C.closedForms p)
    (β : C.closedForms q) (h : α ∈ C.exactForms p) :
    C.closedWedge p q α β ∈ C.exactForms (p + q) := by
  cases p with
  | zero =>
      rw [C.exactForms_zero] at h
      have hZero : α = 0 := (Submodule.mem_bot ℝ).mp h
      rw [hZero, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
  | succ p =>
      rw [C.exactForms_succ] at h
      obtain ⟨a, rfl⟩ := h
      apply C.mem_boundaries_of_val_eq (Nat.add_right_comm p 1 q) _ (C.wedge a β.val)
      exact C.wedge_differential_left a β.val β.property

private theorem closedWedge_mem_boundaries_right {p q : ℕ} (α : C.closedForms p)
    (β : C.closedForms q) (h : β ∈ C.exactForms q) :
    C.closedWedge p q α β ∈ C.exactForms (p + q) := by
  cases q with
  | zero =>
      rw [C.exactForms_zero] at h
      have hZero : β = 0 := (Submodule.mem_bot ℝ).mp h
      rw [hZero, map_zero]
      exact Submodule.zero_mem _
  | succ q =>
      rw [C.exactForms_succ] at h
      obtain ⟨b, rfl⟩ := h
      apply C.mem_boundaries_of_val_eq rfl _ ((((-1 : ℤˣ) ^ p)⁻¹) • C.wedge α.val b)
      exact C.wedge_differential_right α.val b α.property

/-- Bilinear multiplication of real closed-form classes using the actual wedge. -/
def quotientWedge (p q : ℕ) :
    C.closedFormQuotient p →ₗ[ℝ]
      C.closedFormQuotient q →ₗ[ℝ] C.closedFormQuotient (p + q) := by
  let projection := (C.exactForms (p + q)).mkQ
  let product := (C.closedWedge p q).compr₂ₛₗ projection
  refine product.liftQ₂ (C.exactForms p) (C.exactForms q) ?_ ?_
  · intro α h
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro β
    change projection (C.closedWedge p q α β) = 0
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact C.closedWedge_mem_boundaries_left α β h
  · intro β h
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro α
    change projection (C.closedWedge p q α β) = 0
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact C.closedWedge_mem_boundaries_right α β h

theorem quotientWedge_mk {p q : ℕ} (α : C.closedForms p) (β : C.closedForms q) :
    C.quotientWedge p q ((C.exactForms p).mkQ α) ((C.exactForms q).mkQ β) =
      (C.exactForms (p + q)).mkQ (C.closedWedge p q α β) := rfl

private theorem quotient_cast_mk {p q : ℕ} (e : p = q) (α : C.closedForms p) :
    (e ▸ (C.exactForms p).mkQ α : C.closedFormQuotient q) =
      (C.exactForms q).mkQ (e ▸ α) := by
  subst q
  rfl

/-- Associativity of the wedge on actual closed-form classes. -/
theorem quotientWedge_assoc {p q r : ℕ} (α : C.closedFormQuotient p)
    (β : C.closedFormQuotient q) (γ : C.closedFormQuotient r) :
    (Nat.add_assoc p q r ▸ C.quotientWedge (p + q) r (C.quotientWedge p q α β) γ :
      C.closedFormQuotient (p + (q + r))) =
      C.quotientWedge p (q + r) α (C.quotientWedge q r β γ) := by
  refine Submodule.Quotient.induction_on (C.exactForms p) α ?_
  intro a
  refine Submodule.Quotient.induction_on (C.exactForms q) β ?_
  intro b
  refine Submodule.Quotient.induction_on (C.exactForms r) γ ?_
  intro c
  simp only [← Submodule.mkQ_apply, quotientWedge_mk, quotient_cast_mk, closedWedge_assoc]

/-- The quotient product of even-degree classes is commutative. -/
theorem quotientWedge_even_comm {p q : ℕ} (α : C.closedFormQuotient (2 * p))
    (β : C.closedFormQuotient (2 * q)) :
    (Nat.add_comm (2 * p) (2 * q) ▸ C.quotientWedge (2 * p) (2 * q) α β :
      C.closedFormQuotient (2 * q + 2 * p)) = C.quotientWedge (2 * q) (2 * p) β α := by
  refine Submodule.Quotient.induction_on (C.exactForms (2 * p)) α ?_
  intro a
  refine Submodule.Quotient.induction_on (C.exactForms (2 * q)) β ?_
  intro b
  simp only [← Submodule.mkQ_apply, quotientWedge_mk, quotient_cast_mk, closedWedge_comm]
  have hSign : (-1 : ℤˣ) ^ ((2 * q) * (2 * p)) = 1 := by
    rw [Nat.mul_assoc, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow]
  rw [hSign, one_smul]

/-- The class of the constant real unit. -/
def quotientWedgeUnit : C.closedFormQuotient 0 := (C.exactForms 0).mkQ C.closedWedgeUnit

theorem quotientWedgeUnit_right {n : ℕ} (α : C.closedFormQuotient n) :
    C.quotientWedge n 0 α C.quotientWedgeUnit = α := by
  refine Submodule.Quotient.induction_on (C.exactForms n) α ?_
  intro a
  change C.quotientWedge n 0 ((C.exactForms n).mkQ a)
    ((C.exactForms 0).mkQ C.closedWedgeUnit) = (C.exactForms n).mkQ a
  exact (C.quotientWedge_mk a C.closedWedgeUnit).trans
    (congrArg (C.exactForms n).mkQ (C.closedWedgeUnit_right a))

/-- Multiplication in the actual cohomology object of each pair of degrees. -/
def cohomologyWedge (p q : ℕ) :
    C.cohomology p →ₗ[ℝ] C.cohomology q →ₗ[ℝ] C.cohomology (p + q) :=
  let toCohom := (C.cohomologyQuotientEquiv (p + q)).symm.toLinearMap
  ((C.quotientWedge p q).compr₂ₛₗ toCohom).compl₁₂
    (C.cohomologyQuotientEquiv p).toLinearMap (C.cohomologyQuotientEquiv q).toLinearMap

end WP.Geometry.Cohomology.OpenSmoothChartArrows
