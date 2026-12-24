import Papers.WP.Proof.AlgebraicGeometry.HomogeneousAwayScalarChange
import Mathlib.RingTheory.GradedAlgebra.TensorProduct

/-! The actual homogeneous affine chart rings commute with arbitrary scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra TensorProduct HomogeneousLocalization
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S A : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]
  (G : ℕ → Submodule R A) [GradedAlgebra G]

/-- The original graded algebra map into its actual graded coefficient extension. -/
def gradedProjScalarMap : G →+*ᵍ fun i => (G i).baseChange S where
  toRingHom := (Algebra.TensorProduct.includeRight (R := R) (A := S)).toRingHom
  map_mem := fun hx => Submodule.tmul_mem_baseChange_of_mem _ hx

/-- The component base change is the genuine direct-sum component isomorphism,
with no flatness restriction on the change of coefficients. -/
def gradedProjScalarComponent (i : ℕ) : S ⊗[R] G i ≃ₗ[S] (G i).baseChange S :=
  LinearEquiv.ofBijective ((G i).toBaseChange S) (DirectSum.toBaseChange_bijective (S := S) G i)

/-- The component isomorphism sends each tensor to its literal tensor in the whole algebra. -/
theorem gradedProjScalarComponent_tmul (i : ℕ) (s : S) (x : G i) :
    (gradedProjScalarComponent G i (s ⊗ₜ[R] x)).val =
      s • (gradedProjScalarMap G : G →+*ᵍ fun n => (G n).baseChange S) x.val := by
  change s ⊗ₜ[R] x.val = s • ((1 : S) ⊗ₜ[R] x.val)
  simp [TensorProduct.smul_tmul']

variable {a : A}

local instance gradedOriginalChartRingAlgebra : Algebra R (Away G a) :=
  ((fromZeroRingHom G _).comp (algebraMap R (G 0))).toAlgebra

local instance gradedChangedChartRingAlgebra :
    Algebra S (Away (fun i => (G i).baseChange S)
      ((gradedProjScalarMap G : G →+*ᵍ fun n => (G n).baseChange S) a)) :=
  ((fromZeroRingHom (fun i => (G i).baseChange S) _).comp (algebraMap S ((G 0).baseChange S))).toAlgebra

/-- The actual homogeneous affine chart commutes with arbitrary scalar extension. -/
def gradedProjScalarChartOfDegree {d : ℕ} (ha : a ∈ G d) : S ⊗[R] Away G a ≃ₐ[S]
    Away (fun i => (G i).baseChange S) ((gradedProjScalarMap G : G →+*ᵍ fun n => (G n).baseChange S) a) :=
  homogeneousAwayScalarChangeOfDegree (R := R) (S := S) (A := A) (B := S ⊗[R] A)
    G (fun i => (G i).baseChange S) (gradedProjScalarMap G) ha
      (gradedProjScalarComponent G) (gradedProjScalarComponent_tmul G)

/-- The localized map is the original degree-zero localization of the graded scalar map. -/
theorem gradedProjScalarChartOfDegree_tmul {d : ℕ} (ha : a ∈ G d) (s : S) (x : Away G a) :
    gradedProjScalarChartOfDegree G ha (s ⊗ₜ[R] x) =
      algebraMap S (Away (fun i => (G i).baseChange S)
        ((gradedProjScalarMap G : G →+*ᵍ fun n => (G n).baseChange S) a)) s *
      Away.map (gradedProjScalarMap G : G →+*ᵍ fun n => (G n).baseChange S) a x :=
  homogeneousAwayScalarChangeOfDegree_tmul (R := R) (S := S) (A := A) (B := S ⊗[R] A)
    G (fun i => (G i).baseChange S) (gradedProjScalarMap G) ha
      (gradedProjScalarComponent G) (gradedProjScalarComponent_tmul G) s x

/-- The actual degree-one affine chart commutes with arbitrary scalar extension. -/
def gradedProjScalarChart (ha : a ∈ G 1) : S ⊗[R] Away G a ≃ₐ[S]
    Away (fun i => (G i).baseChange S) ((gradedProjScalarMap G : G →+*ᵍ fun n => (G n).baseChange S) a) :=
  homogeneousAwayScalarChange (R := R) (S := S) (A := A) (B := S ⊗[R] A)
    G (fun i => (G i).baseChange S) (gradedProjScalarMap G) ha
      (gradedProjScalarComponent G) (gradedProjScalarComponent_tmul G)

/-- The localized map is the original degree-zero localization of the graded scalar map. -/
theorem gradedProjScalarChart_tmul (ha : a ∈ G 1) (s : S) (x : Away G a) :
    gradedProjScalarChart G ha (s ⊗ₜ[R] x) =
      algebraMap S (Away (fun i => (G i).baseChange S)
        ((gradedProjScalarMap G : G →+*ᵍ fun n => (G n).baseChange S) a)) s *
      Away.map (gradedProjScalarMap G : G →+*ᵍ fun n => (G n).baseChange S) a x :=
  homogeneousAwayScalarChange_tmul (R := R) (S := S) (A := A) (B := S ⊗[R] A)
    G (fun i => (G i).baseChange S) (gradedProjScalarMap G) ha
      (gradedProjScalarComponent G) (gradedProjScalarComponent_tmul G) s x

end WP.AlgebraicGeometry
