import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedWeakCoordinateChange
import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.CylinderH1TraceTarget

/-! Weak derivatives of a periodic function are translation-covariant a.e.
This is proved by the exactly approved local C1 chain rule and genuine weak
derivative uniqueness, not added as a quotient/H1 hypothesis. -/

noncomputable section

open Set MeasureTheory

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def cylinderAngularShift (t : ℝ) (p : Plane) : Plane := p + (0, t)

theorem cylinderAngularShift_fderiv (t : ℝ) (p : Plane) :
    fderiv ℝ (cylinderAngularShift t) p = ContinuousLinearMap.id ℝ Plane :=
  ((hasFDerivAt_id p).add_const (0, t)).fderiv

theorem weakGradientOn_cylinder_shift (lo hi t : ℝ) (u gx gy : Plane → ℂ)
    (hw : WeakGradientOn (openCylinder lo hi) u gx gy) :
    WeakGradientOn (openCylinder lo hi) (u ∘ cylinderAngularShift t)
      (gx ∘ cylinderAngularShift t) (gy ∘ cylinderAngularShift t) := by
  have ho : IsOpen (openCylinder lo hi) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hmaps (s : ℝ) : MapsTo (cylinderAngularShift s)
      (openCylinder lo hi) (openCylinder lo hi) := by
    intro p hp
    change lo < p.1 ∧ p.1 < hi at hp
    change lo < p.1 + 0 ∧ p.1 + 0 < hi
    simpa only [add_zero] using hp
  have hinv (s : ℝ) (p : Plane) :
      cylinderAngularShift (-s) (cylinderAngularShift s p) = p := by
    simp [cylinderAngularShift, add_assoc]
  have h := ApprovedClassical.weak_coordinate_change (openCylinder lo hi) (openCylinder lo hi)
    ho ho (cylinderAngularShift (-t)) (cylinderAngularShift t)
    ((contDiff_id.add contDiff_const).contDiffOn)
    ((contDiff_id.add contDiff_const).contDiffOn) (hmaps (-t)) (hmaps t)
    (fun p _ => by simpa only [neg_neg] using hinv (-t) p)
    (fun p _ => hinv t p) u gx gy hw
  simpa only [cylinderAngularShift_fderiv, ContinuousLinearMap.id_apply, Prod.fst, Prod.snd,
    one_smul, zero_smul, zero_add, add_zero, Function.comp_def] using h

theorem periodic_weak_gradient_integer_covariance (lo hi : ℝ) (u gx gy : Plane → ℂ)
    (hw : WeakGradientOn (openCylinder lo hi) u gx gy) (hp : cylinderPeriodic u) (n : ℤ) :
    (gx ∘ cylinderAngularShift (n : ℝ)) =ᵐ[volume.restrict (openCylinder lo hi)] gx ∧
    (gy ∘ cylinderAngularShift (n : ℝ)) =ᵐ[volume.restrict (openCylinder lo hi)] gy := by
  have ho : IsOpen (openCylinder lo hi) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hu : u ∘ cylinderAngularShift (n : ℝ) = u := by
    funext p
    rcases p with ⟨r, theta⟩
    have ht : Function.Periodic (fun a : ℝ => u (r, a)) 1 := hp r
    simpa only [Function.comp_apply, cylinderAngularShift, Prod.mk_add_mk, add_zero, mul_one]
      using ht.int_mul n theta
  have hshift := weakGradientOn_cylinder_shift lo hi (n : ℝ) u gx gy hw
  rw [hu] at hshift
  exact weakGradientOn_unique ho hshift hw

end WP.V5.Stage1.FermiCollar
