import Papers.WP.Proof.Geometry.CompactRadialMeasurability.JointMass
import Mathlib.MeasureTheory.Measure.Prod

/-! Actual random radial Fubini on the original class-valued law. Joint
measurability is proved upstream; it is not an incoming hypothesis or field. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.RadialClass

theorem ae_radial_sphereMass_zero (x : CompactGHP) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), sphereMass x r = 0 := by
  apply ae_iff.mpr
  exact (sphereMass_nonzero_countable x).measure_zero (volume.restrict (Ioi 0))

theorem measurable_class_family_radial_fubini {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → CompactGHP) (hg : Measurable g) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), ∀ᵐ ω ∂P, sphereMass (g ω) r = 0 := by
  have hm : Measurable (fun p : Ω × ℝ => sphereMass (g p.1) p.2) :=
    measurable_joint_sphereMass.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  have hset : MeasurableSet {p : Ω × ℝ | sphereMass (g p.1) p.2 = 0} :=
    hm (measurableSet_singleton (0 : ℝ≥0∞))
  apply (Measure.ae_ae_comm hset).mp
  exact ae_of_all _ (fun ω => ae_radial_sphereMass_zero (g ω))

/-- Entire original theorem telescope, with ONLY AE measurability of the
actual compact GHP isometry class. No raw varying-carrier measurability is added. -/
theorem random_compact_null_radial_boundaries_proved {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → CompactPointedMeasured)
    (hX : AEMeasurable (fun ω => toCompactGHP (X ω)) P) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), ∀ᵐ ω ∂P,
      NullRadialBoundary (X ω).toPointedMeasured r.toNNReal := by
  let g : Ω → CompactGHP := hX.mk (fun ω => toCompactGHP (X ω))
  have hg : Measurable g := hX.measurable_mk
  have heq : (fun ω => toCompactGHP (X ω)) =ᵐ[P] g := hX.ae_eq_mk
  have hr := measurable_class_family_radial_fubini P g hg
  filter_upwards [hr, ae_restrict_mem measurableSet_Ioi] with r hr hpos
  filter_upwards [hr, heq] with ω hω heq
  have hh : sphereMass (toCompactGHP (X ω)) r = 0 := by rw [heq]; exact hω
  rw [sphereMass_mk] at hh
  change (X ω).measure (sphere (X ω).root (r.toNNReal : ℝ)) = 0
  simpa only [Real.coe_toNNReal r (le_of_lt hpos)] using hh

end WP.V5.MeasuredGeometry.RadialClass
