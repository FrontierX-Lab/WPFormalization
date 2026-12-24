import Papers.WP.Proof.Geometry.ActualCylinderCompact.CompactTest
import Papers.WP.Proof.Geometry.PeriodicCutoffs.Sums

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CylinderCompact
open WP.V5.Stage1.CylinderCalibration WP.V5.Stage1.CompactCalibration WP.V5.Stage1.PeriodicPartition
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- The canonical actual SL conjugator normalizes the SAME generator,
including its possible central sign. -/
def normalizedPoint (A:SL(2,ℝ)) (hA:2 < |Matrix.trace A.val|) (z:ℍ):ℍ:=
  (conjugator A hA)⁻¹ • z

/-- Full original signed integer powers shift t by the actual translation
length and preserve r, on ALL points of H. -/
theorem normalized_generator_coordinates (A:SL(2,ℝ)) (hA:2 < |Matrix.trace A.val|)
    (k:ℤ) (z:ℍ):
    globalCoordinates (normalizedPoint A hA (A^k • z))=
      ((globalCoordinates (normalizedPoint A hA z)).1+k*translationLength A,
        (globalCoordinates (normalizedPoint A hA z)).2):=by
  change radialShear (coordinates A hA (A^k • z))=_
  rw [coordinates_zpow]
  apply Prod.ext
  · change (coordinates A hA z).2+k*translationLength A+
      Real.log (Real.cosh (Real.arsinh (coordinates A hA z).1))=
      ((coordinates A hA z).2+Real.log (Real.cosh (Real.arsinh (coordinates A hA z).1)))+
        k*translationLength A
    ring
  · rfl

theorem normalized_generator_time (A:SL(2,ℝ)) (hA:2 < |Matrix.trace A.val|)
    (k:ℤ) (z:ℍ):
    waistTime (normalizedPoint A hA (A^k • z))=
      waistTime (normalizedPoint A hA z)+k*translationLength A:=by
  simpa only [globalCoordinates_fst] using congrArg Prod.fst (normalized_generator_coordinates A hA k z)

theorem normalized_generator_radius (A:SL(2,ℝ)) (hA:2 < |Matrix.trace A.val|)
    (k:ℤ) (z:ℍ):
    waistRadius (normalizedPoint A hA (A^k • z))=waistRadius (normalizedPoint A hA z):=by
  simpa only [globalCoordinates_snd] using congrArg Prod.snd (normalized_generator_coordinates A hA k z)

/-- The actual periodWeight is truly summable on the actual generator
orbit; the sum-one theorem is not a default tsum or an interface field. -/
theorem actual_generator_weight_summable (A:SL(2,ℝ)) (hA:2 < |Matrix.trace A.val|) (z:ℍ):
    Summable (fun k:ℤ=>periodWeight (translationLength A)
      (waistTime (normalizedPoint A hA (A^k • z)))):=by
  simp_rw [normalized_generator_time]
  exact translated_summable _ _ (translationLength_pos A hA)
    (fun t ht=>periodWeight_zero_left _ t (translationLength_pos A hA) ht)
    (fun t ht=>periodWeight_zero_right _ t (translationLength_pos A hA) ht) _

theorem actual_generator_weight_sum_one (A:SL(2,ℝ)) (hA:2 < |Matrix.trace A.val|) (z:ℍ):
    (∑'k:ℤ,periodWeight (translationLength A)
      (waistTime (normalizedPoint A hA (A^k • z))))=1:=by
  simp_rw [normalized_generator_time]
  exact actual_periodWeight_periodization _ (translationLength_pos A hA) _

/-- The full original deck orbit of the GENUINE compact smooth test sums
to its radial cutoff, preserving the original physical period. -/
theorem actual_generator_cylinderTest_sum (A:SL(2,ℝ)) (hA:2 < |Matrix.trace A.val|)
    (R:ℝ) (z:ℍ):
    (∑'k:ℤ,cylinderTest (translationLength A) R (normalizedPoint A hA (A^k • z)))=
      radialCutoff (waistRadius (normalizedPoint A hA z)/R):=by
  have he (k:ℤ):cylinderTest (translationLength A) R (normalizedPoint A hA (A^k • z))=
      periodWeight (translationLength A) (waistTime (normalizedPoint A hA (A^k • z)))*
        radialCutoff (waistRadius (normalizedPoint A hA z)/R):=by
    rw [cylinderTest,waistCutoff,ite_eq_left (show 0 < ((normalizedPoint A hA (A^k • z)):ℂ).im from
      (normalizedPoint A hA (A^k • z)).im_pos),
      normalized_generator_radius]
  simp_rw [he]
  rw [tsum_mul_right,actual_generator_weight_sum_one,one_mul]

end WP.V5.Stage1.CylinderCompact
