import Papers.WP.Proof.Local.Joint.PrimitiveAxes
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness
import Papers.WP.Proof.Geometry.HyperbolicAxisClassification

/-! Actual PSL positive axes inherit the existing metric period theorem by
lifting ONE element to SL. No lift of the subgroup or freeness of its raw
SL preimage is used. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.BasedCarrier
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

def IsAxial (a : PSL2) : Prop :=
  ∃ axis : ℝ → ℍ, Isometry axis ∧ ∃ P : ℝ, 0 < P ∧
    ∀ t, a • axis t = axis (t + P)

theorem isAxial_mk_iff (A : SL(2, ℝ)) :
    IsAxial (QuotientGroup.mk A : PSL2) ↔ 2 < |Matrix.trace A.val| := by
  constructor
  · rintro ⟨a, ha, P, hp, ht⟩
    exact WP.Geometry.HyperbolicModel.Axial.AxisClassification.hyperbolic_of_positive_axis
      A a ha P hp ht
  · intro hh
    exact ⟨WP.Geometry.HyperbolicModel.Axial.Classification.hyperbolicAxis A hh,
      WP.Geometry.HyperbolicModel.Axial.Classification.isometry_hyperbolicAxis A hh,
      WP.Geometry.HyperbolicModel.Axial.translationLength A,
      WP.Geometry.HyperbolicModel.Axial.Classification.translationLength_pos A hh,
      WP.Geometry.HyperbolicModel.Axial.Classification.hyperbolicAxis_translates A hh⟩

theorem psl_period_le_displacement (g : PSL2) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (htrans : ∀ t, g • a t = a (t + P)) (z : ℍ) :
    P ≤ dist z (g • z) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  exact WP.Geometry.HyperbolicModel.Axial.Uniqueness.period_le_displacement
    A a ha P hP htrans z

theorem psl_period_eq_translationLength (g : PSL2) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (htrans : ∀ t, g • a t = a (t + P)) :
    P = sInf (range fun z : ℍ => dist z (g • z)) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  exact WP.Geometry.HyperbolicModel.Axial.Uniqueness.period_eq_translationLength
    A a ha P hP htrans

/-- The pre-existing ordinary specification is now proved on EVERY actual
surface group, rather than retained as a geometry field. -/
theorem axisPeriodTranslationLength (Gamma : SurfaceGroup) : AxisPeriodTranslationLength Gamma := by
  intro a
  exact psl_period_eq_translationLength _ a.axis a.isometry a.period a.period_pos a.translates

theorem axis_period_le_displacement {Gamma : SurfaceGroup} (a : PSLAxis Gamma) (z : ℍ) :
    a.period ≤ dist z ((a.deck : PSL2) • z) :=
  psl_period_le_displacement _ a.axis a.isometry a.period a.period_pos a.translates z

theorem axial_ne_one {g : PSL2} (hg : IsAxial g) : g ≠ 1 := by
  intro he
  obtain ⟨a, ha, P, hp, ht⟩ := hg
  have hh := psl_period_le_displacement g a ha P hp ht UpperHalfPlane.I
  rw [he, one_smul, dist_self] at hh
  exact (not_le_of_gt hp) hh

/-- The actual minimum-displacement locus; no primitive root is chosen. -/
def axisSet (g : PSL2) : Set ℍ :=
  {z | dist z (g • z) = sInf (range fun x : ℍ => dist x (g • x))}

theorem axisSet_eq_range (g : PSL2) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hp : 0 < P) (ht : ∀ t, g • a t = a (t + P)) : axisSet g = range a := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have hh := WP.Geometry.HyperbolicModel.Axial.AxisClassification.hyperbolic_of_positive_axis
    A a ha P hp ht
  have hr := WP.Geometry.HyperbolicModel.Axial.Uniqueness.range_axis_eq A hh a ha P hp ht
  ext z
  change dist z (A • z) = WP.Geometry.HyperbolicModel.Axial.translationLength A ↔ z ∈ range a
  rw [hr]
  exact WP.Geometry.HyperbolicModel.Axial.Uniqueness.hyperbolic_minimum_iff A hh z

end WP.V5.Local.BasedCarrier
