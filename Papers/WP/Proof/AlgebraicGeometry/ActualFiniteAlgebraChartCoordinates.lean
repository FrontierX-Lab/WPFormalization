import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Polynomial.Degree.Defs

/-! The finite data of an actual finite projective chart algebra. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {D A : Type} [CommRing D] [CommRing A] [Algebra D A]

/-- A finite projective chart algebra is read by a split module presentation.
The unit and multiplication use the same original columns and the same rows. -/
structure ActualFiniteAlgebraChartCoordinates (n : ℕ) where
  read : (Fin n → D) →ₗ[D] A
  lift : A →ₗ[D] (Fin n → D)
  read_lift : read.comp lift = LinearMap.id

namespace ActualFiniteAlgebraChartCoordinates

variable {n : ℕ} (c : ActualFiniteAlgebraChartCoordinates (D := D) (A := A) n)

/-- The original generating column. -/
def column (j : Fin n) : A := c.read (Pi.single j 1)

/-- The coefficient projector. -/
def project : Matrix (Fin n) (Fin n) D :=
  Matrix.of (fun i j => c.lift (c.column j) i)

/-- The fixed coefficient vector of the actual algebra unit. -/
def unitVector : Fin n → D := c.lift 1

/-- The fixed coefficient vector of the actual product of two original columns. -/
def productVector (i j : Fin n) : Fin n → D := c.lift (c.column i * c.column j)

private theorem readLift (z : A) : c.read (c.lift z) = z :=
  DFunLike.congr_fun c.read_lift z

private theorem readSum (v : Fin n → D) : c.read v = ∑ i, v i • c.column i := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [column, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

theorem project_mulVec (v : Fin n → D) : c.project.mulVec v = c.lift (c.read v) := by
  funext i
  rw [Matrix.mulVec_apply_eq_sum, readSum c v, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact mul_comm _ _

theorem project_idempotent : c.project * c.project = c.project := by
  ext i j
  have e : (c.project * c.project) i j = (c.project.mulVec (c.lift (c.column j))) i := by
    rw [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum]
    rfl
  rw [e, project_mulVec, readLift]
  rfl

theorem read_eq_zero_iff (v : Fin n → D) : c.read v = 0 ↔ c.project.mulVec v = 0 := by
  rw [project_mulVec]
  exact (LinearMap.map_eq_zero_iff c.lift (Function.LeftInverse.injective (readLift c))).symm

theorem project_unit : c.project.mulVec c.unitVector = c.unitVector := by
  rw [project_mulVec, unitVector, readLift]

theorem project_product (i j : Fin n) :
    c.project.mulVec (c.productVector i j) = c.productVector i j := by
  rw [project_mulVec, productVector, readLift]

theorem read_unit : c.read c.unitVector = 1 := readLift c 1

theorem read_product (i j : Fin n) : c.read (c.productVector i j) = c.column i * c.column j :=
  readLift c (c.column i * c.column j)

end ActualFiniteAlgebraChartCoordinates

/-- Every actual finite projective algebra admits the indicated finite column data. -/
theorem exists_actualFiniteAlgebraChartCoordinates [Module.Finite D A] [Module.Projective D A] :
    ∃ n, Nonempty (ActualFiniteAlgebraChartCoordinates (D := D) (A := A) n) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' D A
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  exact ⟨n, ⟨⟨f, g, hg⟩⟩⟩

/-- All coefficients needed for a polynomial chart are bounded at once. -/
theorem exists_actualPolynomialChartCoefficientBound {R C : Type}
    [CommRing R] [CommRing C] [Algebra (Polynomial R) C] {n : ℕ}
    (c : ActualFiniteAlgebraChartCoordinates (D := Polynomial R) (A := C) n) :
    ∃ k : ℕ, (∀ i j, (c.project i j).natDegree ≤ k) ∧
      (∀ i, (c.unitVector i).natDegree ≤ k) ∧
      ∀ i j b, (c.productVector i j b).natDegree ≤ k := by
  let a (i : Fin n) := (c.unitVector i).natDegree
  let b (i : Fin n × Fin n) := (c.project i.1 i.2).natDegree
  let d (i : Fin n × Fin n × Fin n) := (c.productVector i.1 i.2.1 i.2.2).natDegree
  let A := Finset.univ.sup a
  let B := Finset.univ.sup b
  let D := Finset.univ.sup d
  exact ⟨A ⊔ B ⊔ D, fun i j => (Finset.le_sup (f := b) (Finset.mem_univ (i, j))).trans
      (le_sup_right.trans le_sup_left),
    fun i => (Finset.le_sup (f := a) (Finset.mem_univ i)).trans (le_sup_left.trans le_sup_left),
    fun i j k => (Finset.le_sup (f := d) (Finset.mem_univ (i, j, k))).trans le_sup_right⟩

end WP.AlgebraicGeometry
