import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ClampedHarmonicWeak

/-! The constructed periodic weak-H1 profile descends to the ORIGINAL cyclic
orbit quotient. Its values, continuity and weak gradient use the actual axial
SL frame and the original upper-half-plane differential coordinates. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates

def actualCyclicHarmonicTrial (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (R : ℝ) (p q : ℂ) : OrbitSurface (Subgroup.zpowers A) → ℂ :=
  periodicCyclicFunction A hA (clampedComplexHarmonic R p q)
    (clampedComplexHarmonic_periodic R p q)

theorem actualCyclicHarmonicTrial_frame (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (R : ℝ) (p q : ℂ) (x : Plane) :
    actualCyclicHarmonicTrial A hA R p q (OrbitSurface.projection (Subgroup.zpowers A)
      (conjugator A hA • fermiPoint x.1 (translationLength A * x.2))) =
      clampedComplexHarmonic R p q x :=
  periodicCyclicFunction_actual_frame A hA _ _ x

theorem actualCyclicHarmonicTrial_continuous (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (R : ℝ) (hR : 0 < R) (p q : ℂ) : Continuous (actualCyclicHarmonicTrial A hA R p q) := by
  apply (OrbitSurface.continuous_iff (Subgroup.zpowers A) _).mpr
  have h := (clampedComplexHarmonic_continuous R hR p q).comp (axialFermiChart A hA).continuous
  exact h.congr fun z => (periodicCyclicFunction_projection A hA
    (clampedComplexHarmonic R p q) (clampedComplexHarmonic_periodic R p q) z).symm

theorem actualCyclicHarmonicTrial_weak (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (R : ℝ) (hR : 0 < R) (p q : ℂ) :
    WeakGradientOn
      (framedOpenSet (conjugator A hA) (physicalFermiStrip (translationLength A) (-R - 1) (R + 1)))
      (planeLift (Subgroup.zpowers A) (actualCyclicHarmonicTrial A hA R p q))
      (moebiusWeakGradientX (conjugator A hA)
        (fermiWeakGradientX (translationLength A) (clampedComplexHarmonicDX R p q)
          (clampedComplexHarmonicDY R p q))
        (fermiWeakGradientY (translationLength A) (clampedComplexHarmonicDX R p q)
          (clampedComplexHarmonicDY R p q)))
      (moebiusWeakGradientY (conjugator A hA)
        (fermiWeakGradientX (translationLength A) (clampedComplexHarmonicDX R p q)
          (clampedComplexHarmonicDY R p q))
        (fermiWeakGradientY (translationLength A) (clampedComplexHarmonicDX R p q)
          (clampedComplexHarmonicDY R p q))) :=
  actual_cyclic_lift_weakGradient A hA (-R - 1) (R + 1)
    (clampedComplexHarmonic R p q) (clampedComplexHarmonicDX R p q)
    (clampedComplexHarmonicDY R p q) (clampedComplexHarmonic_periodic R p q)
    (clampedComplexHarmonic_weak R hR p q)

end WP.V5.Stage1.FermiCollar
