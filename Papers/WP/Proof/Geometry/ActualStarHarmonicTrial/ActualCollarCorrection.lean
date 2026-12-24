import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualCoreBaseline

/-! An actual ambient collar correction is harmonic minus its original-side
constant. Its frame formula is proved on the genuine embedded collar; it
vanishes outside the trimming radius inside that collar. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.External.ShortLoopStraighteningGeometry

def actualCyclicRadialCoordinate (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (x : OrbitSurface (Subgroup.zpowers A)) : ℝ := Real.arsinh (quotientCoordinates A hA x).1

theorem actualCyclicRadialCoordinate_projection (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (z : ℍ) :
    actualCyclicRadialCoordinate A hA (OrbitSurface.projection (Subgroup.zpowers A) z) =
      (axialFermiChart A hA z).1 := rfl

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    [DiscreteTopology (Subgroup.zpowers (gamma : SL(2, ℝ)))]

def actualEmbeddedRadialCoordinate (y : actualStandardCyclicCollarImage Gamma gamma hgamma) : ℝ :=
  actualCyclicRadialCoordinate gamma hgamma
    (((simple_lift_cyclic_collar_isOpenEmbedding
      Gamma f hf F hF gamma hend hgamma).toIsEmbedding.toHomeomorph.symm y).val)

theorem actualEmbeddedRadialCoordinate_value
    (x : cyclicTube gamma hgamma (Real.arsinh (1 / Real.sinh (translationLength gamma / 2)))) :
    actualEmbeddedRadialCoordinate Gamma f hf F hF gamma hend hgamma
        ⟨cyclicInclusion Gamma gamma x.val, ⟨x, rfl⟩⟩ =
      actualCyclicRadialCoordinate gamma hgamma x.val := by
  unfold actualEmbeddedRadialCoordinate
  exact congrArg (fun z => actualCyclicRadialCoordinate gamma hgamma z.val)
    ((simple_lift_cyclic_collar_isOpenEmbedding
      Gamma f hf F hF gamma hend hgamma).toIsEmbedding.toHomeomorph_symm_apply x)

omit [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] f hf F hF hend in
theorem actual_cyclic_standard_collar_frame_mem (x : Plane)
    (hx : |x.1| < Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ)))
        (conjugator gamma hgamma • fermiPoint x.1 (translationLength gamma * x.2)) ∈
      cyclicTube gamma hgamma (Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) := by
  change Metric.infDist _ _ < _
  rw [actual_cyclic_distance_Fermi, axialFermiChart_frame]
  exact hx

omit [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] f hf F hF hend in
theorem actual_standard_collar_frame_mem (x : Plane)
    (hx : |x.1| < Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    OrbitSurface.projection Gamma
        (conjugator gamma hgamma • fermiPoint x.1 (translationLength gamma * x.2)) ∈
      actualStandardCyclicCollarImage Gamma gamma hgamma := by
  exact ⟨⟨_, actual_cyclic_standard_collar_frame_mem Gamma gamma hgamma x hx⟩, rfl⟩

theorem actualEmbeddedHarmonicTrial_frame (R : ℝ) (p q : ℂ) (x : Plane)
    (hx : |x.1| < Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    actualEmbeddedHarmonicTrial Gamma f hf F hF gamma hend hgamma R p q
      ⟨OrbitSurface.projection Gamma
          (conjugator gamma hgamma • fermiPoint x.1 (translationLength gamma * x.2)),
        actual_standard_collar_frame_mem Gamma gamma hgamma x hx⟩ =
      clampedComplexHarmonic R p q x := by
  let z := conjugator gamma hgamma • fermiPoint x.1 (translationLength gamma * x.2)
  let y : cyclicTube gamma hgamma (Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :=
    ⟨OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) z,
      actual_cyclic_standard_collar_frame_mem Gamma gamma hgamma x hx⟩
  exact (actualEmbeddedHarmonicTrial_value Gamma f hf F hF gamma hend hgamma R p q y).trans
    (actualCyclicHarmonicTrial_frame gamma hgamma R p q x)

theorem actualEmbeddedRadialCoordinate_frame (x : Plane)
    (hx : |x.1| < Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    actualEmbeddedRadialCoordinate Gamma f hf F hF gamma hend hgamma
      ⟨OrbitSurface.projection Gamma
          (conjugator gamma hgamma • fermiPoint x.1 (translationLength gamma * x.2)),
        actual_standard_collar_frame_mem Gamma gamma hgamma x hx⟩ = x.1 := by
  let z := conjugator gamma hgamma • fermiPoint x.1 (translationLength gamma * x.2)
  let y : cyclicTube gamma hgamma (Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :=
    ⟨OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) z,
      actual_cyclic_standard_collar_frame_mem Gamma gamma hgamma x hx⟩
  have h := actualEmbeddedRadialCoordinate_value Gamma f hf F hF gamma hend hgamma y
  rw [actualCyclicRadialCoordinate_projection, axialFermiChart_frame] at h
  exact h

open Classical in
def actualCollarCorrection (R : ℝ) (p q : ℂ) (y : OrbitSurface Gamma) : ℂ :=
  if h : y ∈ actualStandardCyclicCollarImage Gamma gamma hgamma then
    actualEmbeddedHarmonicTrial Gamma f hf F hF gamma hend hgamma R p q ⟨y, h⟩ -
      if actualEmbeddedRadialCoordinate Gamma f hf F hF gamma hend hgamma ⟨y, h⟩ ≤ 0 then p else q
  else 0

theorem actualCollarCorrection_frame (R : ℝ) (p q : ℂ) (x : Plane)
    (hx : |x.1| < Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    actualCollarCorrection Gamma f hf F hF gamma hend hgamma R p q
        (OrbitSurface.projection Gamma
          (conjugator gamma hgamma • fermiPoint x.1 (translationLength gamma * x.2))) =
      clampedComplexHarmonic R p q x - (if x.1 ≤ 0 then p else q) := by
  have hm := actual_standard_collar_frame_mem Gamma gamma hgamma x hx
  unfold actualCollarCorrection
  rw [dite_eq_left hm,
    actualEmbeddedHarmonicTrial_frame Gamma f hf F hF gamma hend hgamma R p q x hx,
    actualEmbeddedRadialCoordinate_frame Gamma f hf F hF gamma hend hgamma x hx]

end WP.V5.Stage1.FermiCollar
