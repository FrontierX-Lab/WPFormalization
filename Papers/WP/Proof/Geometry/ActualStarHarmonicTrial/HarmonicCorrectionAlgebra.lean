import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualCollarCorrection

/-! Exact linearity and support of the constructed actual collar correction.
The two original core constants are retained; no energy estimate is assumed. -/

noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.External.ShortLoopStraighteningGeometry

def clampedHarmonicTrialMap (R : ℝ) : (ℂ × ℂ) →ₗ[ℂ] (Plane → ℂ) where
  toFun a := clampedComplexHarmonic R a.1 a.2
  map_add' a b := by
    funext x
    simp only [clampedComplexHarmonic, cylinderGlue, complexHarmonicCylinder,
      complexHarmonicRadial, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a b := by
    funext x
    simp only [clampedComplexHarmonic, cylinderGlue, complexHarmonicCylinder,
      complexHarmonicRadial, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem clampedComplexHarmonic_left (R : ℝ) (hR : 0 < R) (p q : ℂ)
    (x : Plane) (hx : x.1 ≤ -R) : clampedComplexHarmonic R p q x = p := by
  simp only [clampedComplexHarmonic, cylinderGlue, ite_eq_left (show x.1 ≤ R by linarith),
    ite_eq_left hx]

theorem clampedComplexHarmonic_right (R : ℝ) (hR : 0 < R) (p q : ℂ)
    (x : Plane) (hx : R ≤ x.1) : clampedComplexHarmonic R p q x = q := by
  by_cases he : x.1 = R
  · simp only [clampedComplexHarmonic, cylinderGlue, he, ite_eq_left le_rfl,
      ite_eq_right (show ¬R ≤ -R by linarith), complexHarmonicCylinder,
      complexHarmonicRadial_right R p q hR]
  · simp only [clampedComplexHarmonic, cylinderGlue,
      ite_eq_right (not_le.mpr (lt_of_le_of_ne hx (Ne.symm he)))]

theorem clampedComplexHarmonic_diagonal (R : ℝ) (p : ℂ) (x : Plane) :
    clampedComplexHarmonic R p p x = p := by
  simp only [clampedComplexHarmonic, cylinderGlue, complexHarmonicCylinder,
    complexHarmonicRadial, sub_self, mul_zero, add_zero, ite_self]

def actualCyclicHarmonicTrialMap (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (R : ℝ) : (ℂ × ℂ) →ₗ[ℂ] (OrbitSurface (Subgroup.zpowers A) → ℂ) where
  toFun a := actualCyclicHarmonicTrial A hA R a.1 a.2
  map_add' a b := by
    funext x
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) x
    change clampedComplexHarmonic R (a.1 + b.1) (a.2 + b.2) (axialFermiChart A hA z) = _
    exact congrFun ((clampedHarmonicTrialMap R).map_add a b) (axialFermiChart A hA z)
  map_smul' a b := by
    funext x
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) x
    change clampedComplexHarmonic R (a * b.1) (a * b.2) (axialFermiChart A hA z) = _
    exact congrFun ((clampedHarmonicTrialMap R).map_smul a b) (axialFermiChart A hA z)

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    [DiscreteTopology (Subgroup.zpowers (gamma : SL(2, ℝ)))]

def actualCollarCorrectionMap (R : ℝ) : (ℂ × ℂ) →ₗ[ℂ] (OrbitSurface Gamma → ℂ) where
  toFun a := actualCollarCorrection Gamma f hf F hF gamma hend hgamma R a.1 a.2
  map_add' a b := by
    classical
    funext x
    change actualCollarCorrection Gamma f hf F hF gamma hend hgamma R
        (a.1 + b.1) (a.2 + b.2) x =
      actualCollarCorrection Gamma f hf F hF gamma hend hgamma R a.1 a.2 x +
        actualCollarCorrection Gamma f hf F hF gamma hend hgamma R b.1 b.2 x
    unfold actualCollarCorrection actualEmbeddedHarmonicTrial
    split_ifs with hx hr
    · rw [show actualCyclicHarmonicTrial gamma hgamma R (a.1 + b.1) (a.2 + b.2) =
          actualCyclicHarmonicTrial gamma hgamma R a.1 a.2 +
            actualCyclicHarmonicTrial gamma hgamma R b.1 b.2 from
          (actualCyclicHarmonicTrialMap gamma hgamma R).map_add a b]
      simp only [Pi.add_apply]
      ring
    · rw [show actualCyclicHarmonicTrial gamma hgamma R (a.1 + b.1) (a.2 + b.2) =
          actualCyclicHarmonicTrial gamma hgamma R a.1 a.2 +
            actualCyclicHarmonicTrial gamma hgamma R b.1 b.2 from
          (actualCyclicHarmonicTrialMap gamma hgamma R).map_add a b]
      simp only [Pi.add_apply]
      ring
    · simp
  map_smul' a b := by
    classical
    funext x
    change actualCollarCorrection Gamma f hf F hF gamma hend hgamma R
        (a * b.1) (a * b.2) x =
      a * actualCollarCorrection Gamma f hf F hF gamma hend hgamma R b.1 b.2 x
    unfold actualCollarCorrection actualEmbeddedHarmonicTrial
    split_ifs with hx hr
    · rw [show actualCyclicHarmonicTrial gamma hgamma R (a * b.1) (a * b.2) =
          a • actualCyclicHarmonicTrial gamma hgamma R b.1 b.2 from
          (actualCyclicHarmonicTrialMap gamma hgamma R).map_smul a b]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · rw [show actualCyclicHarmonicTrial gamma hgamma R (a * b.1) (a * b.2) =
          a • actualCyclicHarmonicTrial gamma hgamma R b.1 b.2 from
          (actualCyclicHarmonicTrialMap gamma hgamma R).map_smul a b]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp

theorem actualCollarCorrection_frame_zero (R : ℝ) (hR : 0 < R) (p q : ℂ) (x : Plane)
    (hx : |x.1| < Real.arsinh (1 / Real.sinh (translationLength gamma / 2)))
    (hout : R ≤ |x.1|) :
    actualCollarCorrection Gamma f hf F hF gamma hend hgamma R p q
        (OrbitSurface.projection Gamma
          (conjugator gamma hgamma • fermiPoint x.1 (translationLength gamma * x.2))) = 0 := by
  rw [actualCollarCorrection_frame Gamma f hf F hF gamma hend hgamma R p q x hx]
  rcases le_or_gt x.1 0 with hl | hr
  · rw [ite_eq_left hl, clampedComplexHarmonic_left R hR p q x
      (by rw [abs_of_nonpos hl] at hout; linarith)]
    exact sub_self p
  · rw [ite_eq_right (not_le.mpr hr), clampedComplexHarmonic_right R hR p q x
      (by rw [abs_of_pos hr] at hout; exact hout)]
    exact sub_self q

end WP.V5.Stage1.FermiCollar
