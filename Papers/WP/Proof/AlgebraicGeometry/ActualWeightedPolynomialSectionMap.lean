import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-! The actual polynomial coordinate map respects homogeneous weights
when each coordinate is an original section of the specified degree. -/

noncomputable section
set_option autoImplicit false

open MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A]
  (G : ℕ → Submodule R A) [GradedAlgebra G] (w : ι → ℕ) (v : ι → A)
  (hv : ∀ i, v i ∈ G (w i))

include hv in
private theorem eval_mem {n : ℕ} {p : MvPolynomial ι R}
    (hp : p ∈ weightedHomogeneousSubmodule R w n) : aeval v p ∈ G n := by
  classical
  change p.IsWeightedHomogeneous w n at hp
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro a ha
  rw [aeval_monomial, ← Algebra.smul_def]
  apply Submodule.smul_mem
  have hWeight : Finsupp.weight w a = n := hp (Finsupp.mem_support_iff.mp ha)
  rw [← hWeight, Finsupp.weight_apply]
  exact SetLike.prod_pow_mem_graded G w v a (fun j _ => hv j)

/-- The actual graded polynomial map from the given section coordinates. -/
def actualWeightedPolynomialSectionMap (v : ι → A) (hv : ∀ i, v i ∈ G (w i)) :
    let := weightedGradedAlgebra R w
    weightedHomogeneousSubmodule R w →+*ᵍ G :=
  let := weightedGradedAlgebra R w
  ⟨(aeval v).toRingHom, fun {i x} hx => eval_mem G w v hv (n := i) (p := x) hx⟩

/-- Each original coordinate evaluates to its given homogeneous section. -/
theorem actualWeightedPolynomialSectionMap_X (i : ι) :
    let := weightedGradedAlgebra R w
    actualWeightedPolynomialSectionMap G w v hv (X i) = v i := by
  change aeval v (X i) = v i
  exact aeval_X v i

/-- Every section in the span of an actual degree's generating family is
the value of a weight-homogeneous linear polynomial in that family. -/
theorem exists_actualWeightedPolynomialLinearLift (d : ℕ) (v : ι → A)
    (hv : ∀ i, v i ∈ G d) (hSpan : Submodule.span R (Set.range v) = G d)
    (z : A) (hz : z ∈ G d) :
    let := weightedGradedAlgebra R (fun _ : ι => d)
    ∃ p : MvPolynomial ι R, p ∈ weightedHomogeneousSubmodule R (fun _ : ι => d) d ∧
      actualWeightedPolynomialSectionMap G (fun _ => d) v hv p = z := by
  let P := weightedHomogeneousSubmodule R (fun _ : ι => d) d
  let a : MvPolynomial ι R →ₐ[R] A := aeval v
  have h : G d ≤ P.map a.toLinearMap := by
    rw [← hSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, isWeightedHomogeneous_X R (fun _ : ι => d) i, aeval_X v i⟩
  obtain ⟨p, hp, hEval⟩ := h hz
  change a p = z at hEval
  exact ⟨p, hp, hEval⟩

end WP.AlgebraicGeometry.MarkedCurves
