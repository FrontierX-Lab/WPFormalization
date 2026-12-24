import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualCyclicPieceL2

/-! The SAME original quotient function produces the H1 inward trial on the
actual cyclic deck quotient. Both the entire upstairs equality and actual
quotient L2 mass are conclusions, not extra source or measurability fields. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Task2.CriticalMoving

/-- Genuine actual cyclic recovery, retaining the exact original surface,
deck element, physical length, whole lift, original outer values, area and
physical energy. This does not yet assert a global cut-surface trial space. -/
theorem actual_surface_cyclic_H1_recovery (Γ : Subgroup SL(2, ℝ))
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (gamma : Γ) (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    (R : ℝ) (hR : 0 < R)
    (hsmall : translationLength gamma * Real.cosh R ≤ (2 * Real.exp 1)⁻¹) :
    letI _cyclicDiscrete : DiscreteTopology (Subgroup.zpowers (gamma : SL(2, ℝ))) :=
      cyclic_discreteTopology gamma hgamma
    letI _cyclicFree : IsCancelSMul (Subgroup.zpowers (gamma : SL(2, ℝ))) ℍ :=
      cyclic_isCancelSMul gamma hgamma
    ∃ w gx gy : Plane → ℂ, ∃ U : OrbitSurface (Subgroup.zpowers (gamma : SL(2, ℝ))) → ℂ,
      WeakGradientOn (openCylinder 0 (R + 1)) w gx gy ∧ cylinderPeriodic w ∧
      MemLp U 2 ((OrbitSurface.area (Subgroup.zpowers (gamma : SL(2, ℝ)))).restrict
        (OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) ''
          axialFermiPeriodCell gamma hgamma 0 (R + 1))) ∧
      (∀ z : ℍ, U (OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) z) =
        w (axialFermiChart gamma hgamma z)) ∧
      (∀ p : Plane, R < p.1 →
        U (OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ)))
          (conjugator gamma hgamma • fermiPoint p.1 (translationLength gamma * p.2))) =
        u (OrbitSurface.projection Γ
          (conjugator gamma hgamma • fermiPoint p.1 (translationLength gamma * p.2)))) ∧
      Integrable (cylinderWeakPhysicalDensity (translationLength gamma) gx gy)
        (modeCellMeasure 0 (R + 1)) ∧
      (∫ p, cylinderWeakPhysicalDensity (translationLength gamma) gx gy p
        ∂modeCellMeasure 0 (R + 1)) ≤ 3 * physicalCylinderEnergy (translationLength gamma)
          R (R + 1) (complexConjugatedFermiPullback Γ u (conjugator gamma hgamma)
            (translationLength gamma)) := by
  let _cyclicDiscrete : DiscreteTopology (Subgroup.zpowers (gamma : SL(2, ℝ))) :=
    cyclic_discreteTopology gamma hgamma
  let _cyclicFree : IsCancelSMul (Subgroup.zpowers (gamma : SL(2, ℝ))) ℍ :=
    cyclic_isCancelSMul gamma hgamma
  let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) (translationLength gamma)
  have hv : ContDiff ℝ 1 v := contDiff_complexConjugatedFermiPullback Γ u hu _ _
  have hp : cylinderPeriodic v := actual_quotient_Fermi_periodic Γ u gamma hgamma
  obtain ⟨w, gx, gy, hw, hpw, hmass, hsame, hI, hE⟩ :=
    original_outer_H1_glued_extension (translationLength gamma)
      R (translationLength_pos gamma hgamma) hR hsmall v hv hp
  let U := periodicCyclicFunction gamma hgamma w hpw
  refine ⟨w, gx, gy, U, hw, hpw,
    periodicCyclicFunction_memLp_periodCell gamma hgamma (R + 1) (by linarith) w hpw hmass,
    (fun z => periodicCyclicFunction_projection gamma hgamma w hpw z), ?_, hI, hE⟩
  intro p hpr
  dsimp only [U]
  rw [periodicCyclicFunction_actual_frame]
  exact hsame p hpr

end WP.V5.Stage1.FermiCollar
