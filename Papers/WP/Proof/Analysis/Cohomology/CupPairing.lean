import Papers.WP.Proof.Analysis.Cohomology.TopCohomology
import Papers.WP.Proof.Analysis.Cohomology.CurvaturePairing

/-! Genuine integration on the even cup-product ring. This is the same actual
Bochner integral already descended by global Stokes, now on total even classes. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveWedge
open ProjectiveDeRham ProjectiveStokes Cohomology.ParityDifferential

/-- Integrate the actual top component of a closed even global form. -/
def evenCycleIntegral : projectiveDGA.evenCycles →ₗ[ℝ] ℂ where
  toFun a := projectiveIntegral a.val.2.2
  map_add' _a _b := map_add projectiveIntegral _ _
  map_smul' r _a := map_smul projectiveIntegral r _

/-- Global Stokes makes integration well-defined on the actual even cup ring. -/
def cupIntegral : ProjectiveEvenCohomology →ₗ[ℝ] ℂ :=
  (projectiveDGA.evenBoundaries.restrictScalars ℝ).liftQ evenCycleIntegral (by
    rintro a ⟨b, hb⟩
    change projectiveIntegral a.val.2.2 = 0
    have h2 := congrArg (fun x : TotalForm => x.2.2) hb
    change atlasDifferential 1 b.2.1 = a.val.2.2 at h2
    rw [← h2, projective_stokes])

@[simp] theorem cupIntegral_evenClass (a : projectiveDGA.evenCycles) :
    cupIntegral (projectiveDGA.evenClassMap a) = projectiveIntegral a.val.2.2 := rfl

@[simp] theorem cupIntegral_evenTwoClass (w : atlasForms 2) :
    cupIntegral (evenTwoClass w) = projectiveIntegral w := rfl

def normalizedCupPairing : ProjectiveEvenCohomology →ₗ[ℝ] ℂ :=
  (Complex.I / (2 * Real.pi)) • cupIntegral

/-- The already proved degree-two pairing is exactly the restriction of this
pairing on the actual even cohomology ring. -/
theorem normalizedCupPairing_twoClassInclusion (x : ProjectiveH2) :
    normalizedCupPairing (twoClassInclusion x) = normalizedPairing x := by
  obtain ⟨w, rfl⟩ := exactTwoForms.mkQ_surjective x
  rfl

/-- The original actual curvature, now represented in the cup-product ring. -/
def curvatureCupClass : ProjectiveEvenCohomology := evenTwoClass curvatureAtlas

theorem curvatureCupClass_eq : curvatureCupClass = twoClassInclusion curvatureClass := rfl

theorem normalizedCupPairing_curvatureCupClass : normalizedCupPairing curvatureCupClass = 1 := by
  rw [curvatureCupClass_eq, normalizedCupPairing_twoClassInclusion,
    normalizedPairing_curvatureClass]

theorem curvatureCupClass_ne_zero : curvatureCupClass ≠ 0 := by
  rw [curvatureCupClass_eq]
  exact fun h => curvatureClass_ne_zero (twoClassInclusion_injective (h.trans (map_zero _).symm))

theorem curvatureCupClass_square : curvatureCupClass * curvatureCupClass = 0 :=
  evenTwoClass_mul curvatureAtlas curvatureAtlas

/-- The unit acts as the ordinary scalar cup-product unit. -/
theorem unit_cup_curvature_pairing : normalizedCupPairing (1 * curvatureCupClass) = 1 := by
  rw [one_mul, normalizedCupPairing_curvatureCupClass]

end WP.Geometry.ProjectiveWedge
