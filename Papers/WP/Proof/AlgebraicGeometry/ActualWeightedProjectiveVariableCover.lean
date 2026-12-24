import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! The original equal-weight projective scheme is covered by its coordinate variables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousIdeal MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R ι : Type} [CommRing R] (d : ℕ)

private abbrev W := weightedHomogeneousSubmodule R (fun _ : ι => d)
local notation "G" => W (R := R) (ι := ι) d
local instance : GradedAlgebra G := weightedGradedAlgebra _ _

private theorem irrelevant_le_variables :
    (irrelevant G).toIdeal ≤ Ideal.span (Set.range (X : ι → MvPolynomial ι R)) := by
  classical
  apply (toIdeal_irrelevant_le _).mpr
  intro n hn p hp
  rw [← Set.image_univ]
  apply mem_ideal_span_X_image.mpr
  intro m hm
  by_contra! h
  have hm₀ : m = 0 := by
    ext i
    exact h i (Set.mem_univ i)
  have hdeg := hp (Finsupp.mem_support_iff.mp hm)
  change Finsupp.weight (fun _ : ι => d) m = n at hdeg
  rw [hm₀, map_zero] at hdeg
  omega

/-- The literal variables cover the positive equal-weight projective space. -/
theorem actualWeightedProjective_variableCover (hd : 0 < d) (x : Proj G) :
    ∃ i : ι, x ∈ Proj.basicOpen G (X i) := by
  classical
  let s : ι → MvPolynomial ι R := X
  have hs (i : ι) : s i ∈ G d := isWeightedHomogeneous_X R (fun _ : ι => d) i
  let U := Proj.affineOpenCoverOfIrrelevantLESpan G s hs (fun _ => hd) (irrelevant_le_variables d)
  refine ⟨U.idx x, ?_⟩
  have h := U.covers x
  change x ∈ (Proj.awayι G (s (U.idx x)) (hs _) hd).opensRange at h
  rwa [Proj.opensRange_awayι] at h

end WP.AlgebraicGeometry.MarkedCurves
