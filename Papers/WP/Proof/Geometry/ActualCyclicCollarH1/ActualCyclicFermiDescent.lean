import Papers.WP.Proof.Geometry.ActualFermiWeakTransport.ActualH2H1Extension

/-! A period-one Fermi function descends to the ACTUAL cyclic deck quotient.
The quotient is the existing orbit relation on H2. It is not replaced by a
product cylinder, and signed deck powers shift exactly by their true period. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates

def axialFermiChart (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) : ℍ ≃ₜ Plane :=
  (Homeomorph.smul (conjugator A hA)⁻¹).trans
    (physicalFermiHomeomorph (translationLength A) (translationLength_pos A hA).ne').symm

theorem axialFermiChart_formula (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (z : ℍ) :
    axialFermiChart A hA z =
      (Real.arsinh (coordinates A hA z).1,
        ((coordinates A hA z).2 + Real.log (Real.cosh (Real.arsinh (coordinates A hA z).1))) /
          translationLength A) := rfl

theorem axialFermiChart_frame (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (p : Plane) :
    axialFermiChart A hA
      (conjugator A hA • fermiPoint p.1 (translationLength A * p.2)) = p := by
  change (physicalFermiHomeomorph (translationLength A)
    (translationLength_pos A hA).ne').symm
      ((conjugator A hA)⁻¹ •
        (conjugator A hA • fermiPoint p.1 (translationLength A * p.2))) = p
  rw [inv_smul_smul]
  exact (physicalFermiHomeomorph (translationLength A)
    (translationLength_pos A hA).ne').symm_apply_apply p

theorem axialFermiChart_zpow (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (n : ℤ) (z : ℍ) :
    axialFermiChart A hA (A ^ n • z) =
      ((axialFermiChart A hA z).1, (axialFermiChart A hA z).2 + (n : ℝ)) := by
  rw [axialFermiChart_formula, coordinates_zpow, axialFermiChart_formula]
  dsimp only
  apply Prod.ext
  · rfl
  · have hell : translationLength A ≠ 0 := (translationLength_pos A hA).ne'
    field_simp
    ring

theorem periodic_axial_quotient_invariant (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (v : Plane → ℂ) (hp : cylinderPeriodic v)
    (gamma : Subgroup.zpowers A) (z : ℍ) :
    v (axialFermiChart A hA (gamma • z)) = v (axialFermiChart A hA z) := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp gamma.property
  change v (axialFermiChart A hA ((gamma : SL(2, ℝ)) • z)) = _
  rw [← hn, axialFermiChart_zpow]
  have ht : Function.Periodic (fun theta => v ((axialFermiChart A hA z).1, theta)) 1 :=
    hp (axialFermiChart A hA z).1
  simpa only [mul_one] using ht.int_mul n (axialFermiChart A hA z).2

def periodicCyclicFunction (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (v : Plane → ℂ) (hp : cylinderPeriodic v) : OrbitSurface (Subgroup.zpowers A) → ℂ :=
  OrbitSurface.descend (Subgroup.zpowers A) (fun z => v (axialFermiChart A hA z))
    (periodic_axial_quotient_invariant A hA v hp)

theorem periodicCyclicFunction_projection (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (v : Plane → ℂ) (hp : cylinderPeriodic v) (z : ℍ) :
    periodicCyclicFunction A hA v hp (OrbitSurface.projection (Subgroup.zpowers A) z) =
      v (axialFermiChart A hA z) := rfl

theorem periodicCyclicFunction_actual_frame (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (v : Plane → ℂ) (hp : cylinderPeriodic v) (p : Plane) :
    periodicCyclicFunction A hA v hp (OrbitSurface.projection (Subgroup.zpowers A)
      (conjugator A hA • fermiPoint p.1 (translationLength A * p.2))) = v p := by
  rw [periodicCyclicFunction_projection, axialFermiChart_frame]

end WP.V5.Stage1.FermiCollar
