import Papers.WP.Proof.Analysis.Cohomology.TotalRing
import Papers.WP.Proof.Analysis.Cohomology.EvenCohomology

/-! The actual global projective forms instantiate the differential algebra:
the differential is the genuine chart exterior derivative, not additional data. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveWedge
open ProjectiveDeRham

@[simp] theorem zero_scalarProduct {n : ℕ} (a : atlasForms n) : scalarProduct 0 a = 0 := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  exact zero_smul ℂ _

@[simp] theorem scalarProduct_zero {n : ℕ} (f : atlasForms 0) :
    scalarProduct f (0 : atlasForms n) = 0 := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  exact smul_zero _

@[simp] theorem wedgeOne_neg_left (a b : atlasForms 1) : wedgeOne (-a) b = -wedgeOne a b := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  change ((wedgeOne (-a) b).val i).val z v = -((wedgeOne a b).val i).val z v
  rw [wedgeOne_apply, wedgeOne_apply]
  change (-((a.val i).val z (fun _ => v 0))) * ((b.val i).val z (fun _ => v 1)) -
    (-((a.val i).val z (fun _ => v 1))) * ((b.val i).val z (fun _ => v 0)) = _
  ring

/-- The genuine total graded Leibniz rule, with parity supplying the sign. -/
theorem totalDifferential_leibniz (a b : TotalForm) :
    totalDifferential (a * b) = totalDifferential a * b + totalParity a * totalDifferential b := by
  apply Prod.ext
  · change (0 : atlasForms 0) = scalarProduct 0 b.1 + scalarProduct a.1 0
    simp
  · apply Prod.ext
    · change atlasDifferential 0 (scalarProduct a.1 b.1) =
        (scalarProduct 0 b.2.1 + scalarProduct b.1 (atlasDifferential 0 a.1)) +
        (scalarProduct a.1 (atlasDifferential 0 b.1) + scalarProduct 0 (-a.2.1))
      simp only [zero_scalarProduct, zero_add, add_zero]
      exact (global_scalar_zero_leibniz a.1 b.1).trans (add_comm _ _)
    · change atlasDifferential 1 (scalarProduct a.1 b.2.1 + scalarProduct b.1 a.2.1) =
        (scalarProduct 0 b.2.2 + scalarProduct b.1 (atlasDifferential 1 a.2.1) +
          wedgeOne (atlasDifferential 0 a.1) b.2.1) +
        (scalarProduct a.1 (atlasDifferential 1 b.2.1) + scalarProduct 0 a.2.2 +
          wedgeOne (-a.2.1) (atlasDifferential 0 b.1))
      simp only [zero_scalarProduct, zero_add, add_zero, map_add, global_scalar_one_leibniz,
        wedgeOne_neg_left, wedgeOne_anticomm a.2.1 (atlasDifferential 0 b.1), neg_neg]
      abel

/-- Actual global de Rham data on the same projective line. All input laws are
proved from actual forms and the actual exterior derivative in this batch. -/
def projectiveDGA : Cohomology.ParityDifferential ℝ TotalForm where
  parity := parityEquiv
  parity_involutive := totalParity_involutive
  d := totalDifferential
  square_zero := totalDifferential_squared
  odd := totalDifferential_odd
  leibniz := totalDifferential_leibniz

instance : projectiveDGA.EvenCommutes where
  comm a b ha _ := total_even_central a b ha

/-- The ring of total de Rham classes, with its genuine quotient multiplication. -/
abbrev ProjectiveCohomologyRing := projectiveDGA.CohomologyRing

/-- The commutative even de Rham cohomology ring of the actual projective line. -/
abbrev ProjectiveEvenCohomology := projectiveDGA.EvenRing

instance : CommRing ProjectiveEvenCohomology := inferInstance
instance : Algebra ℝ ProjectiveEvenCohomology := inferInstance

end WP.Geometry.ProjectiveWedge
