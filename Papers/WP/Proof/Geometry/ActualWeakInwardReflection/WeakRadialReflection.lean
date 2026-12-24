import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalWeakH1EnergyExtension
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedWeakCoordinateChange
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.WeakPhysicalEnergyL2

/-! Exact radial reflection of the actual period-one weak cylinder function.
It reverses the radial weak derivative, preserves physical energy and keeps
the original angular period. It is not a new geometric comparison premise. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def radialReflection (p : Plane) : Plane := (-p.1, p.2)

theorem radialReflection_involution (p : Plane) :
    radialReflection (radialReflection p) = p := by
  simp only [radialReflection, neg_neg]

theorem radialReflection_contDiff : ContDiff ℝ 1 radialReflection := by
  unfold radialReflection
  fun_prop

theorem radialReflection_fderiv (p q : Plane) :
    fderiv ℝ radialReflection p q = (-q.1, q.2) := by
  let L : Plane →L[ℝ] Plane :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have he : radialReflection = L := rfl
  rw [he, L.fderiv]
  rfl

theorem radialReflection_openCylinder (lo hi : ℝ) :
    MapsTo radialReflection (openCylinder lo hi) (openCylinder (-hi) (-lo)) := by
  intro p hp
  change -hi < -p.1 ∧ -p.1 < -lo
  constructor <;> linarith [hp.1, hp.2]

theorem radialReflection_weakGradient (lo hi : ℝ) (f gx gy : Plane → ℂ)
    (hw : WeakGradientOn (openCylinder lo hi) f gx gy) :
    WeakGradientOn (openCylinder (-hi) (-lo)) (f ∘ radialReflection)
      (fun p => -gx (radialReflection p)) (gy ∘ radialReflection) := by
  have hopen (a b : ℝ) : IsOpen (openCylinder a b) :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)
  have h := ApprovedClassical.weak_coordinate_change
    (openCylinder lo hi) (openCylinder (-hi) (-lo)) (hopen lo hi) (hopen (-hi) (-lo))
    radialReflection radialReflection radialReflection_contDiff.contDiffOn
    radialReflection_contDiff.contDiffOn (radialReflection_openCylinder lo hi)
    (by simpa only [neg_neg] using radialReflection_openCylinder (-hi) (-lo))
    (fun p _ => radialReflection_involution p) (fun p _ => radialReflection_involution p)
    f gx gy hw
  simpa only [radialReflection_fderiv, Prod.fst, Prod.snd, neg_one_smul,
    zero_smul, one_smul, neg_zero, add_zero, zero_add, Function.comp_def] using h

theorem radialReflection_periodic (f : Plane → ℂ) (hp : cylinderPeriodic f) :
    cylinderPeriodic (f ∘ radialReflection) := fun r theta => hp (-r) theta

theorem radialReflection_measurePreserving :
    MeasurePreserving radialReflection (volume : Measure Plane) volume :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure ℝ))

theorem radialReflection_cell_measure (lo hi : ℝ) :
    MeasurePreserving radialReflection (modeCellMeasure lo hi) (modeCellMeasure (-hi) (-lo)) := by
  have he : radialReflection ⁻¹' (Ioo (-hi) (-lo) ×ˢ Icc (0 : ℝ) 1) =
      Ioo lo hi ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    change ((-hi < -p.1 ∧ -p.1 < -lo) ∧ p.2 ∈ Icc (0 : ℝ) 1) ↔
      ((lo < p.1 ∧ p.1 < hi) ∧ p.2 ∈ Icc (0 : ℝ) 1)
    constructor <;> rintro ⟨⟨h1, h2⟩, ht⟩ <;> refine ⟨⟨?_, ?_⟩, ht⟩ <;> linarith
  have h := radialReflection_measurePreserving.restrict_preimage
    (s := Ioo (-hi) (-lo) ×ˢ Icc (0 : ℝ) 1)
    (measurableSet_Ioo.prod measurableSet_Icc)
  rwa [he] at h

end WP.V5.Stage1.FermiCollar
