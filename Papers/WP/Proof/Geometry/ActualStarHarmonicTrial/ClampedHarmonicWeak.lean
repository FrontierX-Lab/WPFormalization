import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ComplexHarmonicTrial
import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.OriginalH1Gluing

/-! The actual radial harmonic profile is glued to the two original
constant core values through its true matching traces. The full original
weak IBP formulation is retained on an open neighborhood of the full collar. -/

noncomputable section

open Set MeasureTheory Filter

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def clampedComplexHarmonic (R : ℝ) (p q : ℂ) : Plane → ℂ :=
  cylinderGlue R (cylinderGlue (-R) (fun _ => p) (complexHarmonicCylinder R p q)) (fun _ => q)

def clampedComplexHarmonicDX (R : ℝ) (p q : ℂ) : Plane → ℂ :=
  cylinderGlue R (cylinderGlue (-R) 0 (cylinderDX (complexHarmonicCylinder R p q))) 0

def clampedComplexHarmonicDY (R : ℝ) (p q : ℂ) : Plane → ℂ :=
  cylinderGlue R (cylinderGlue (-R) 0 (cylinderDY (complexHarmonicCylinder R p q))) 0

theorem clampedComplexHarmonic_weak (R : ℝ) (hR : 0 < R) (p q : ℂ) :
    WeakGradientOn (openCylinder (-R - 1) (R + 1)) (clampedComplexHarmonic R p q)
      (clampedComplexHarmonicDX R p q) (clampedComplexHarmonicDY R p q) := by
  let v := complexHarmonicCylinder R p q
  have hv : ContDiff ℝ 1 v := complexHarmonicCylinder_C1 R p q
  have hper : cylinderPeriodic v := complexHarmonicCylinder_periodic R p q
  have hp := C1_periodic_hasCylinderH1Traces (-R - 1) (-R) (fun _ : Plane => p)
    contDiff_const (fun _ _ => rfl)
  have hq := C1_periodic_hasCylinderH1Traces R (R + 1) (fun _ : Plane => q)
    contDiff_const (fun _ _ => rfl)
  have hm := C1_periodic_hasCylinderH1Traces (-R) R v hv hper
  have hzX (c : ℂ) : cylinderDX (fun _ : Plane => c) = 0 := by
    funext x
    simp [cylinderDX]
  have hzY (c : ℂ) : cylinderDY (fun _ : Plane => c) = 0 := by
    funext x
    simp [cylinderDY]
  simp only [hzX, hzY] at hp hq
  have hmatchL : (fun _ : ℝ => p) =ᵐ[circleMeasure] fun theta => v (-R, theta) :=
    Eventually.of_forall fun _ => (complexHarmonicRadial_left R p q).symm
  have hmatchR : (fun theta => v (R, theta)) =ᵐ[circleMeasure] fun _ : ℝ => q :=
    Eventually.of_forall fun _ => complexHarmonicRadial_right R p q hR
  have hwL := ApprovedClassical.cylinder_h1_completion_gluing.2 (-R - 1) (-R) R
    (by linarith) (by linarith) (fun _ => p) 0 0 v (cylinderDX v) (cylinderDY v)
    (fun _ => p) (fun _ => p) (fun theta => v (-R, theta)) (fun theta => v (R, theta))
    hp hm hmatchL
  have hwR := ApprovedClassical.cylinder_h1_completion_gluing.2 (-R) R (R + 1)
    (by linarith) (by linarith) v (cylinderDX v) (cylinderDY v) (fun _ => q) 0 0
    (fun theta => v (-R, theta)) (fun theta => v (R, theta)) (fun _ => q) (fun _ => q)
    hm hq hmatchR
  have hopen (a b : ℝ) : IsOpen (openCylinder a b) :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)
  have hweakL : WeakGradientOn (openCylinder (-R - 1) R) (clampedComplexHarmonic R p q)
      (clampedComplexHarmonicDX R p q) (clampedComplexHarmonicDY R p q) := by
    have heq : EqOn (cylinderGlue (-R) (fun _ => p) v)
        (clampedComplexHarmonic R p q) (openCylinder (-R - 1) R) := by
      intro x hx
      simp only [v, clampedComplexHarmonic, cylinderGlue, ite_eq_left (le_of_lt hx.2)]
    have hw := weakGradientOn_congr_function (hopen _ _).measurableSet heq hwL
    apply weakGradientOn_congr_gradient_ae hw
    · apply ae_restrict_of_forall_mem (hopen _ _).measurableSet
      intro x hx
      simp only [v, clampedComplexHarmonicDX, cylinderGlue, ite_eq_left (le_of_lt hx.2)]
    · apply ae_restrict_of_forall_mem (hopen _ _).measurableSet
      intro x hx
      simp only [v, clampedComplexHarmonicDY, cylinderGlue, ite_eq_left (le_of_lt hx.2)]
  have hweakR : WeakGradientOn (openCylinder (-R) (R + 1)) (clampedComplexHarmonic R p q)
      (clampedComplexHarmonicDX R p q) (clampedComplexHarmonicDY R p q) := by
    have heq : EqOn (cylinderGlue R v (fun _ => q))
        (clampedComplexHarmonic R p q) (openCylinder (-R) (R + 1)) := by
      intro x hx
      simp only [v, clampedComplexHarmonic, cylinderGlue, ite_eq_right (not_le.mpr hx.1)]
    have hw := weakGradientOn_congr_function (hopen _ _).measurableSet heq hwR
    apply weakGradientOn_congr_gradient_ae hw
    · apply ae_restrict_of_forall_mem (hopen _ _).measurableSet
      intro x hx
      simp only [v, clampedComplexHarmonicDX, cylinderGlue, ite_eq_right (not_le.mpr hx.1)]
    · apply ae_restrict_of_forall_mem (hopen _ _).measurableSet
      intro x hx
      simp only [v, clampedComplexHarmonicDY, cylinderGlue, ite_eq_right (not_le.mpr hx.1)]
  apply weakGradientOn_mono (Omega := openCylinder (-R - 1) R ∪ openCylinder (-R) (R + 1))
    (fun x hx => ?_) (weakGradientOn_union_open (hopen _ _) (hopen _ _) hweakL hweakR)
  by_cases h : x.1 < R
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨by linarith [le_of_not_gt h], hx.2⟩


theorem clampedComplexHarmonic_continuous (R : ℝ) (hR : 0 < R) (p q : ℂ) :
    Continuous (clampedComplexHarmonic R p q) := by
  have hi : Continuous (cylinderGlue (-R) (fun _ => p) (complexHarmonicCylinder R p q)) := by
    apply continuous_const.if_le (complexHarmonicCylinder_C1 R p q).continuous
      continuous_fst continuous_const
    intro x hx
    change p = complexHarmonicRadial R p q x.1
    rw [hx]
    exact (complexHarmonicRadial_left R p q).symm
  apply hi.if_le continuous_const continuous_fst continuous_const
  intro x hx
  change (if x.1 ≤ -R then p else complexHarmonicCylinder R p q x) = q
  rw [hx]
  simp only [ite_eq_right (show ¬R ≤ -R by linarith), complexHarmonicCylinder, hx,
    complexHarmonicRadial_right R p q hR]

theorem clampedComplexHarmonic_periodic (R : ℝ) (p q : ℂ) :
    cylinderPeriodic (clampedComplexHarmonic R p q) := fun _ _ => rfl

theorem clampedComplexHarmonic_memLp (R : ℝ) (hR : 0 < R) (p q : ℂ) (lo hi : ℝ) :
    MemLp (clampedComplexHarmonic R p q) 2 (modeCellMeasure lo hi) :=
  continuous_memLp_modeCell lo hi _ (clampedComplexHarmonic_continuous R hR p q)

end WP.V5.Stage1.FermiCollar
